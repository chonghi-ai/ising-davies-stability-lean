import ClockLift

/-!
# Realization of every feasible response by a joint finite-window law

Only cells with strictly positive length need a real mark witness.
Even at time zero the construction uses no division by the atom mass.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (x : A)

theorem joint_of_window (hp : ∀ i σ, p i σ ∈ s)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (t y : ℝ) (ht : 0 ≤ t)
    (hw : MarkedWindow s p depth k x t y) : SiteClockWindow s p depth k x t y := by
  obtain ⟨z,hz,he⟩ := hw
  have : Nonempty A := ⟨x⟩
  choose q hq hsum hl hmoment using response_atoms s p depth k x z hz
  let w (n : ℕ) (m : Fin n → ↥s) := orderedClockMass A t n * cellProduct s m
  have hw0 (n : ℕ) (m : Fin n → ↥s) : 0 ≤ w n m :=
    mul_nonneg (by unfold orderedClockMass; positivity)
      (Finset.prod_nonneg fun j _ => Midpoint.mass_nonneg s (hs _ (m j).property).1)
  let Q : ClockJoint A s := fun n u m U => w n m * q n (clockEncode s (u,m)) U
  refine ⟨Q,fun n u m U => mul_nonneg (hw0 n m) (hq _ _ U),?_,?_,?_⟩
  · apply (clockMarginals_iff s Q t).mpr
    intro n u m
    simp only [Q,← Finset.mul_sum,hsum,mul_one,w]
  · intro n u m U hU
    have hn : w n m ≠ 0 := left_ne_zero_of_mul (ne_of_gt hU)
    have hu : 0 < q n (clockEncode s (u,m)) U :=
      lt_of_le_of_ne (hq _ _ U) (right_ne_zero_of_mul (ne_of_gt hU)).symm
    have hm (j : Fin n) : (m j).val ∈ clockCell s (m j) := by
      have hpos := Midpoint.mass_nonneg s (hs _ (m j).property).1
      have hne : Midpoint.mass s (m j).val ≠ 0 := by
        intro h0
        exact (right_ne_zero_of_mul hn) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      exact ⟨sub_pos.mp (lt_of_le_of_ne hpos hne.symm),le_rfl⟩
    exact ⟨_,hm,(rawHistory_iff_local s p depth k hp u _ m hm U).mpr (hl n _ U hu)⟩
  · refine he.congr_fun fun n => ?_
    rw [wordResponse, ← clockEncode_average s t (z n)]
    apply Fintype.sum_congr
    intro u
    apply Fintype.sum_congr
    intro m
    have h := hmoment n (clockEncode s (u,m))
    simp only [terminalMoment] at h
    simp only [terminalMoment,Q,mul_assoc,← Finset.mul_sum,h,w]

theorem markedWindow_iff_siteClock (hp : ∀ i σ, p i σ ∈ s)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (t y : ℝ) (ht : 0 ≤ t) :
    MarkedWindow s p depth k x t y ↔ SiteClockWindow s p depth k x t y :=
  ⟨joint_of_window s p depth k x hp hs t y ht,siteClock_window s p depth k x hp t y⟩

theorem markedClock_iff_siteClock (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) :
    MarkedClockInput d J h β g ↔ SiteClockInput d J h β g := by
  refine ⟨?_,siteClock_marked J h β g⟩
  intro hg t ht R hr
  exact joint_of_window _ _ _ _ _ (heatThresholds_mem _)
    (heatThresholds_bounds _ (torusProb_mem J h β)) _ _ ht (hg t ht R hr)

end
end IsingStability.Stopped

