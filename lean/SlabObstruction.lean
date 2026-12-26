import Proposition83
import RegionalInfluence

/-! # Positive box magnetisation obstructs regional decay -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {n N : ℕ} (d : ℕ) (J β κ : ℝ) (hd : 0 < d)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

theorem slabMag_nonneg (hJ0 : 0 ≤ J) (hb0 : 0 ≤ β) (hN : 2*n+5 ≤ N) :
    0 ≤ slabMag d J β hN true := by
  suffices h : slabMag d J β hN false ≤ slabMag d J β hN true by
    rw [slabMag_neg] at h
    linarith
  let I := slabCore d N n
  let i := slabCentre d hN
  refine le_of_tendsto_of_tendsto
    (thinMean_limit J (2*J) β I (slabSide false) i (by omega) true)
    (thinMean_limit J (2*J) β I (slabSide true) i (by omega) true) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine thin_heat_order (Function.Embedding.refl ↥I) _ _
    (frozenProb_mem J (2*J) β I (slabSide true))
    (frozenProb_mem J (2*J) β I (slabSide false)) ?_ i t ht
  intro k x y hxy
  apply torusProb_mono J (2*J) β hJ0 hb0 k.val
  intro j
  by_cases hj : j ∈ I
  · rw [supportPatch_pos _ _ _ _ hj,supportPatch_pos _ _ _ _ hj]
    exact hxy ⟨j,hj⟩
  rw [supportPatch_neg _ _ _ _ hj,supportPatch_neg _ _ _ _ hj,slabSide_minus]
  exact Bool.false_le _

theorem slabMStar_nonneg (hJ0 : 0 ≤ J) (hb0 : 0 ≤ β) : 0 ≤ slabMStar d J β :=
  le_ciInf fun n => slabMag_nonneg d J β hJ0 hb0 (n := n) le_rfl

include hd hJ hb hk

theorem slabMStar_eq_zero_of_decay (h : AllRegionDecay (d+1) J (2*J) β κ) :
    slabMStar d J β = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (slabMStar_nonneg d J β hJ.le hb)
  intro hm
  obtain ⟨C,c,hC,hc,he⟩ := h
  apply slab_no_exp d J β κ hd hJ hb hk hm (fun n => 2*n+5) (fun _ _ => le_rfl)
  refine ⟨C,1,c,hC,by norm_num,hc,?_⟩
  intro n _ t ht
  rw [Real.rpow_one]
  exact he (2*n+5) (by omega) _ t ht

theorem slab_linear_eventual (hm : 0 < slabMStar d J β) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 2*n+5 ≤ N →
      c * ((n:ℝ)+1) < closedHit (regionD J (2*J) β κ (slabArea d N n)) ε := by
  let k := ⌊Real.log (slabMStar d J β) / Real.log ε⌋₊ + 1
  have hk' : 0 < k := Nat.succ_pos _
  refine ⟨1 / (4 * Real.exp 1 * d * k),by positivity,?_⟩
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).div_const (↑(2*d) : ℝ)
  rw [zero_div] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hm)] with n hn
  intro N hN
  have ht := (slab_hit_long d J β κ hd hJ hb hk hm hN (le_of_lt hn) ε he he1).2
  unfold slabDelay at ht
  rw [div_div] at ht
  simpa only [div_mul_eq_mul_div,one_mul] using ht

end
end IsingStability.Stopped

