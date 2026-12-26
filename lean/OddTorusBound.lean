import MSWGap
import SpectralTime

/-! # Proposition 6.4, with a single external spectral estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- The only MSW input. Both constants precede the dimensionless coupling. -/
def MSWInput (d : ℕ) (Kc : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ K : ℝ, Kc ≤ K → ∀ L : ℕ, 3 ≤ L → N ≤ L → Odd L →
    mswSpectralGap d L K ≤ C * (Real.log L / L)^2

def slowScale (c : ℝ) (L : ℕ) : ℝ := c * (L:ℝ)^2 / (Real.log L)^2

theorem msw_distance (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β κ t : ℝ) (hk : 0 ≤ κ)
    (ht : 0 ≤ t) :
    Real.exp (-(mswSpectralGap d L (β*J))*t) ≤ gibbsDistance d L J 0 β κ t := by
  obtain ⟨hr,f,hf,he⟩ := msw_gap_eigen d hl J β
  exact gibbs_distance_ge_eigen hl J 0 β _ hr f hf he κ t hk ht

theorem msw_time (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β κ : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    Real.log 2 / mswSpectralGap d L (β*J) ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L := by
  obtain ⟨hr,f,hf,he⟩ := msw_gap_eigen d hl J β
  exact eigen_quarter_half hl J 0 β hJ hβ _ hr f hf he κ hk

theorem gap_to_slow {L : ℕ} (hl : 3 ≤ L) {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hg : r ≤ C * (Real.log L / L)^2) :
    slowScale (Real.log 2 / C) L ≤ Real.log 2 / r := by
  have hL : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hp := zero_lt_one.trans hL
  have hlog := Real.log_pos hL
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left h2.le hr hg)
  unfold slowScale
  field_simp

theorem slow_of_spectral_bound (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β κ : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) {C : ℝ} (hC : 0 < C)
    (hg : mswSpectralGap d L (β*J) ≤ C * (Real.log L / L)^2) :
    slowScale (Real.log 2 / C) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L := by
  obtain ⟨ha,hb⟩ := msw_time d hl J β κ hJ hβ hk
  exact ⟨(gap_to_slow hl hC (msw_gap_eigen d hl J β).1 hg).trans ha,hb⟩

/-- Both mixing thresholds. The conclusion is simultaneous in J, β and κ. -/
theorem odd_torus_slow_mixing {d : ℕ} {Kc : ℝ} (hm : MSWInput d Kc) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ J β κ : ℝ, 0 ≤ J → 0 ≤ β → 0 ≤ κ → Kc ≤ β*J →
      ∀ L : ℕ, N ≤ L → Odd L →
        slowScale c L ≤ classicalQuarterTime d J 0 β L ∧
        classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L := by
  obtain ⟨C,hC,N,h⟩ := hm
  refine ⟨Real.log 2 / C,div_pos (Real.log_pos (by norm_num)) hC,max 3 N,?_⟩
  intro J β κ hJ hβ hk he L hl ho
  obtain ⟨h3,hn⟩ := max_le_iff.mp hl
  exact slow_of_spectral_bound d h3 J β κ hJ hβ hk hC (h _ he L h3 hn ho)

end
end IsingStability.Stopped

