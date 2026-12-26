import ThinTimeLeast
import RegionalComparison

/-! # All accuracies for thin regions, including attainment of the threshold -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

open scoped Matrix.Norms.L2Operator

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
    (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

include hl hJ hb hk

set_option maxHeartbeats 500000 in
theorem thin_region_closedHit_le (ε : ℝ) (he : 0 < ε) (t : ℝ) :
    closedHit (regionD J h β κ A) ε ≤ t ↔ 0 ≤ t ∧ regionD J h β κ A t ≤ ε := by
  apply closedHit_le_iff _ _ he (regionD_limit J h β κ A hl hJ hb hk)
    (regionD_mono J h β κ A hl hJ hb hk)
  let D := regionSubsystem J h β κ A
  let X := restrictionLimit J h β κ A
  have ha (s : ℝ) : (0 ≤ s ∧ regionD J h β κ A s ≤ ε) ↔
      0 ≤ s ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D s ρ - X ρ) ≤ ε := by
    apply and_congr_right
    intro hs
    exact ⟨fun him ρ hρ => (mixing_test _ _ (gkls_semigroup D (regionSubsystem_gkls _ _ _ _ _ hk))
      (restriction_projection J h β κ A hl hJ hb hk) s hs ρ hρ).trans him,
      fun hbound => mixing_le (flowLinear D) X s ε hbound⟩
  simp only [ha,Set.ofPred_and,Set.ofPred_forall]
  refine isClosed_Ici.inter (isClosed_iInter fun ρ => isClosed_iInter fun _ => ?_)
  exact (isClosed_traceNorm_le _ _).preimage
    ((orbit_continuous D ρ).sub (continuous_const (y := X ρ)))

theorem thin_region_time (m ε T : ℝ) (hm : 0 < m) (he : 0 < ε) (he1 : ε < 1) (hT : 0 ≤ T)
    (hlow : m ≤ regionD J h β κ A T) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ ε^k < m} k ∧ T / k < closedHit (regionD J h β κ A) ε := by
  let t := closedHit (regionD J h β κ A) ε
  obtain ⟨ht,hd⟩ := (thin_region_closedHit_le J h β κ A hl hJ hb hk ε he t).mp le_rfl
  have hn : 0 ≤ regionD J h β κ A t :=
    (mul_nonneg (by norm_num) (frozenWorst_nonneg J h β A t)).trans
      (regionD_bounds J h β κ A hl hJ hb hk t ht).1
  obtain ⟨k,hk'⟩ := thin_least m ε hm he he1
  have hu := mixing_at_successive_times _ _ (gkls_semigroup _
    (regionSubsystem_gkls J h β κ A hk)) (restriction_projection J h β κ A hl hJ hb hk)
  exact ⟨k,hk',thin_hit_strict (regionD J h β κ A) hu.1 hu.2
      t T m ε ht hT hn hd hlow k hk'.1.1 hk'.1.2⟩

theorem thin_region_paper (s n : ℕ) (m : ℝ) (hm : 0 < m)
    (hlow : 2*m - (1/2:ℝ)^n ≤ regionD J h β κ A (thinTime s n))
    (herr : (1/2:ℝ)^n ≤ m) (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ ε^k < m} k ∧
      (((2*n+1 : ℕ):ℝ)+1)/(32*((s:ℝ)+1)*k) < closedHit (regionD J h β κ A) ε := by
  obtain ⟨k,hk',ht⟩ := thin_region_time J h β κ A hl hJ hb hk m ε (thinTime s n)
    hm he he1 (thinTime_pos s n).le (by linarith only [hlow,herr])
  rw [thinTime_width] at ht
  exact ⟨k,hk',by simpa only [div_div] using ht⟩

end
end IsingStability.Stopped
