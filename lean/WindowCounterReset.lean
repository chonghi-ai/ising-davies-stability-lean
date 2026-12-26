import ClockLawInput

/-!
# Freedom of terminal exterior coordinates

Fixing the terminal value of an unconstrained exterior spin does not
change the observed disagreement, the clock word, or its probability.
The earlier spin history is left untouched.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {s : Finset ℝ}
    {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {x : A}

def WindowWitness (s : Finset ℝ) (p : A → Spin A → ℝ) (depth : A → ℕ)
    (k : ℕ) (x : A) (t y : ℝ) (q : ClockJoint A s) : Prop :=
  (∀ n u m U, 0 ≤ q n u m U) ∧ ClockMarginals s t q ∧ ClockSupport s p depth k q ∧
    HasSum (fun n => ∑ u, ∑ m, terminalMoment x (q n u m)) y

def resetTerminal (i : A) (U : Bool → Spin A) : Bool → Spin A :=
  fun b => Function.update (U b) i false

def resetLaw (i : A) (q : ClockJoint A s) : ClockJoint A s :=
  fun n u m V => ∑ U, if resetTerminal i U = V then q n u m U else 0

omit [Fintype A] in
theorem rawHistory_reset {n : ℕ} {u : Fin n → A} {v : Fin n → ℝ}
    {U : Bool → Spin A} (hu : rawHistory p depth k u v U)
    (i : A) (hi : k ≤ depth i) : rawHistory p depth k u v (resetTerminal i U) := by
  cases n with
  | zero =>
    intro j hj b
    have hji : j ≠ i := by rintro rfl; exact hj.not_ge hi
    rw [resetTerminal,Function.update_of_ne hji]
    exact hu j hj b
  | succ n =>
    obtain ⟨W,hW,h⟩ := hu
    refine ⟨W,hW,fun j hj b => ?_⟩
    have hji : j ≠ i := by rintro rfl; exact hj.not_ge hi
    rw [resetTerminal,Function.update_of_ne hji]
    exact h j hj b

theorem resetLaw_test (i : A) (q : ClockJoint A s) (n : ℕ)
    (u : Fin n → A) (m : Fin n → ↥s) (f : (Bool → Spin A) → ℝ) :
    ∑ V, resetLaw i q n u m V * f V = ∑ U, q n u m U * f (resetTerminal i U) := by
  simp only [resetLaw,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem resetLaw_atom (i : A) (q : ClockJoint A s)
    (hq : ∀ n u m U, 0 ≤ q n u m U) {n : ℕ}
    {u : Fin n → A} {m : Fin n → ↥s} {V : Bool → Spin A} (hv : 0 < resetLaw i q n u m V) :
    ∃ U, 0 < q n u m U ∧ resetTerminal i U = V := by
  obtain ⟨U,_,hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hv)
  by_cases h : resetTerminal i U = V
  · rw [ite_eq_left h] at hU
    exact ⟨U,lt_of_le_of_ne (hq _ _ _ _) hU.symm,h⟩
  · simp [h] at hU

theorem WindowWitness.reset {t y : ℝ} {q : ClockJoint A s}
    (hq : WindowWitness s p depth k x t y q) (hx : depth x < k)
    (i : A) (hi : k ≤ depth i) : WindowWitness s p depth k x t y (resetLaw i q) := by
  obtain ⟨hn,hm,hs,he⟩ := hq
  refine ⟨?_,?_,?_,?_⟩
  · intro n u m V
    apply Finset.sum_nonneg
    intro U _
    split
    · exact hn _ _ _ _
    · exact le_rfl
  · apply (clockMarginals_iff s _ t).mpr
    intro n u m
    have h := resetLaw_test i q n u m (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans ((clockMarginals_iff s q t).mp hm n u m)
  · intro n u m V hv
    obtain ⟨U,hU,rfl⟩ := resetLaw_atom i q hn hv
    obtain ⟨v,hv',hu⟩ := hs n u m U hU
    exact ⟨v,hv',rawHistory_reset hu i hi⟩
  · refine he.congr_fun fun n => ?_
    apply Fintype.sum_congr
    intro u
    apply Fintype.sum_congr
    intro m
    have hxi : x ≠ i := by rintro rfl; exact hx.not_ge hi
    have h := resetLaw_test i q n u m (terminalEvent x)
    simpa only [terminalMoment,terminalEvent,resetTerminal,Function.update_of_ne hxi] using h

end
end IsingStability.Stopped
