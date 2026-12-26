import OddTorusBound
import TimeDichotomy

/-! # An unbounded sequence of lower bounds suffices. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

theorem slow_ratio {τ : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {L : ℕ} (hl : 3 ≤ L)
    (hs : slowScale c L ≤ τ L) : c < timeRatio τ L := by
  have hL : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hp := zero_lt_one.trans hL
  have hn := Real.log_pos hL
  apply (lower_time_iff _ _ _ hl).mp
  apply lt_of_lt_of_le _ hs
  unfold slowScale
  field_simp
  linarith only [Real.log_le_sub_one_of_pos hp]

theorem no_poly_of_frequent_slow {d : ℕ} (τ : ℕ → ℝ) (hp : ∀ b, 3 ≤ b → 0 < τ b)
    {c : ℝ} (hc : 0 < c) (hs : ∃ᶠ L in atTop, slowScale c L ≤ τ L) : ¬ HasPolyTime d τ := by
  intro ht
  obtain ⟨L,hL,h₁,h₂⟩ := (hs.and_eventually ((eventually_ge_atTop (3:ℕ)).and
    ((poly_time_ratio τ hp ht).eventually (gt_mem_nhds hc)))).exists
  exact (slow_ratio hc h₁ hL).not_ge h₂.le

theorem odd_slow_frequent {τ : ℕ → ℝ} {c : ℝ} (N : ℕ)
    (hs : ∀ L : ℕ, N ≤ L → Odd L → slowScale c L ≤ τ L) :
    ∃ᶠ L in atTop, slowScale c L ≤ τ L := by
  rw [frequently_atTop]
  intro b
  exact ⟨2*(b+N)+1,by omega,hs _ (by omega) ⟨_,rfl⟩⟩

theorem msw_no_poly {d : ℕ} {Kc : ℝ} (hm : MSWInput d Kc)
    (J β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : Kc ≤ β * J) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 β κ) ∧
    ¬ HasPolyTime d (classicalQuarterTime d J 0 β) := by
  obtain ⟨c,hc,N,h⟩ := odd_torus_slow_mixing hm
  have hs := h J β κ hJ hβ hk he
  constructor
  · exact no_poly_of_frequent_slow _ (gibbs_half_pos d J 0 β κ hJ hβ hk) hc
      (odd_slow_frequent N fun L hl ho => (hs L hl ho).1.trans (hs L hl ho).2)
  · exact no_poly_of_frequent_slow _ (classical_heat_decay d J 0 β hJ hβ).positive hc
      (odd_slow_frequent N fun L hl ho => (hs L hl ho).1)

end
end IsingStability.Stopped

