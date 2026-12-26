import Free26Region
import SlabPlus

/-! # A continuous finite-shell test reduces the critical hypothesis to a finite-volume inequality -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free
open Filter Topology
variable {d : ℕ} {K J β βc : ℝ}

def shell (d r : ℕ) := cube d (r+1) \ cube d r

def flux (d r : ℕ) (K : ℝ) :=
  2*(d:ℝ)*K * ∑ z ∈ shell d r, finiteCorr K (cube d (r+1)) 0 z

theorem continuous_pair {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (i j : V) : Continuous (fun K => pair K E i j) := by
  unfold pair field
  apply Continuous.div
  · refine continuous_finsetSum _ fun _ _ => continuous_const.mul (Real.continuous_exp.comp ?_)
    exact continuous_finsetSum _ fun _ _ => (continuous_id.div_const _).mul continuous_const
  · refine continuous_finsetSum _ fun _ _ => Real.continuous_exp.comp ?_
    exact continuous_finsetSum _ fun _ _ => (continuous_id.div_const _).mul continuous_const
  intro x
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem continuous_finite (B : Finset (PhaseSite d)) (x y : PhaseSite d) :
    Continuous (fun K => finiteCorr K B x y) := by
  by_cases hx : x ∈ B
  · by_cases hy : y ∈ B
    · simp only [finiteCorr_mem _ hx hy]
      exact continuous_pair _ _ _
    simp only [finiteCorr,hx,hy,dite_eq_left,dite_eq_right,not_false_eq_true]
    exact continuous_const
  simp only [finiteCorr,hx,dite_eq_right,not_false_eq_true]
  exact continuous_const

theorem continuous_flux (d r : ℕ) : Continuous (flux d r) :=
  (continuous_const.mul continuous_id).mul
    (continuous_finsetSum _ fun _ _ => continuous_finite _ _ _)

theorem flux_zero (hK : 0 ≤ K) (hu : Summable (G (d := d) K)) :
    Tendsto (fun r => flux d r K) atTop (𝓝 0) := by
  have hs : Tendsto (fun r => ∑ z ∈ cube d r, G K z) atTop
      (𝓝 (∑' z : PhaseSite d, G K z)) := hu.hasSum.comp (cubes_exhaust d)
  have ht : Tendsto (fun r => ∑ z ∈ shell d r, G K z) atTop (𝓝 0) := by
    have he := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    rw [sub_self] at he
    apply he.congr
    intro r
    exact (Finset.sum_sdiff_eq_sub (show cube d r ⊆ cube d (r+1) by
      intro x hx
      apply (cube_mem x).mpr
      intro j
      exact ((cube_mem x).mp hx j).trans (by norm_cast;omega))).symm
  have hv := ht.const_mul (2*(d:ℝ)*K)
  rw [mul_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
  · intro r
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => finiteCorr_nonneg hK _ _ z)
  intro r
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => finiteCorr_le K _ 0 z)
    (by positivity)

/-- Finite-volume comparison awaiting the Simon-Lieb cut estimate. -/
def Cut (d : ℕ) (J β : ℝ) :=
  ∀ r n : ℕ, boxPlus d J β (n+(r+2)) ≤ flux d r (β*J) * boxPlus d J β n

theorem flux_order (hJ : 0 ≤ J) (hb : 0 ≤ β) (hc : Cut d J β)
    (hm : 0 < slabMStar d J β) (r : ℕ) : 1 ≤ flux d r (β*J) := by
  have hl := slabMStar_limit d J β hJ hb
  have he := le_of_tendsto_of_tendsto (hl.comp (tendsto_add_atTop_nat (r+2)))
    (hl.const_mul (flux d r (β*J))) (Eventually.of_forall (hc r))
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact he) hm

theorem critical_of_cut (hJ : 0 ≤ J) (hc : 0 ≤ βc)
    (hm : ∃ᶠ β in 𝓝[>] βc, 0 < slabMStar d J β)
    (hf : ∀ β > βc, Cut d J β) : Critical d J βc := by
  intro hu
  obtain ⟨r,hr⟩ := ((flux_zero (mul_nonneg hc hJ) hu).eventually
    (eventually_lt_nhds zero_lt_one)).exists
  have ht : Continuous (fun b : ℝ => flux d r (b*J)) :=
    (continuous_flux d r).comp (continuous_id.mul continuous_const)
  have he : ∀ᶠ β in 𝓝[>] βc, flux d r (β*J) < 1 :=
    ((ht.tendsto βc).eventually (eventually_lt_nhds hr)).filter_mono nhdsWithin_le_nhds
  apply hm
  filter_upwards [he,self_mem_nhdsWithin] with β hβ hb hp
  exact hβ.not_ge (flux_order hJ (hc.trans (le_of_lt hb)) (hf β hb) hp r)

end Susc.Free
end
end IsingStability.Stopped
