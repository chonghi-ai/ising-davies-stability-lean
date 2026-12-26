import SpeedDefs

/-!
# Events under the product law on marked words

A scan consumes either the first or the last letter. The law of the
remaining word is the same in both cases, with the original step size.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

def eventFlag (P : Prop) : ℝ := if P then 1 else 0

theorem eventFlag_nonneg (P : Prop) : 0 ≤ eventFlag P := by
  unfold eventFlag
  split <;> norm_num

theorem eventFlag_mono {P Q : Prop} (h : P → Q) : eventFlag P ≤ eventFlag Q := by
  by_cases hp : P
  · simp [eventFlag, hp, h hp]
  · simpa only [eventFlag, ite_eq_right hp] using eventFlag_nonneg Q

variable {Ω X V : Type} [Fintype Ω] {n : ℕ} (w : Ω → ℝ)

def wordEvent (w : Ω → ℝ) (n : ℕ) (P : (Fin n → Ω) → Prop) : ℝ :=
  ∑ a, wordMass w a * eventFlag (P a)

theorem wordEvent_nonneg (hw : ∀ t, 0 ≤ w t) (P : (Fin n → Ω) → Prop) :
    0 ≤ wordEvent w n P :=
  Finset.sum_nonneg fun a _ => mul_nonneg (wordMass_nonneg w hw a) (eventFlag_nonneg _)

theorem wordEvent_mono (hw : ∀ t, 0 ≤ w t) {P Q : (Fin n → Ω) → Prop}
    (h : ∀ a, P a → Q a) : wordEvent w n P ≤ wordEvent w n Q :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (eventFlag_mono (h a))
    (wordMass_nonneg w hw a)

theorem wordEvent_all (hw : ∑ t, w t = 1) (n : ℕ) :
    wordEvent w n (fun _ => True) = 1 := by
  simp [wordEvent, eventFlag, wordMass_total w hw]

theorem wordEvent_union (hw : ∀ t, 0 ≤ w t)
    (P Q : (Fin n → Ω) → Prop) :
    wordEvent w n (fun a => P a ∨ Q a) ≤ wordEvent w n P + wordEvent w n Q := by
  unfold wordEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wordMass_nonneg w hw a)
  by_cases hp : P a <;> by_cases hq : Q a <;> norm_num [eventFlag, hp, hq]

theorem wordEvent_exists (hw : ∀ t, 0 ≤ w t) (N : Finset X)
    (P : X → (Fin n → Ω) → Prop) :
    wordEvent w n (fun a => ∃ x ∈ N, P x a) ≤ ∑ x ∈ N, wordEvent w n (P x) := by
  unfold wordEvent
  rw [Finset.sum_comm (s := N)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (wordMass_nonneg w hw a)
  by_cases h : ∃ x ∈ N, P x a
  · obtain ⟨x,hx,hp⟩ := h
    exact (eventFlag_mono (fun _ => hp)).trans
      (Finset.single_le_sum (f := fun y => eventFlag (P y a))
        (fun _ _ => eventFlag_nonneg _) hx)
  · rw [show eventFlag (∃ x ∈ N, P x a) = 0 from ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ => eventFlag_nonneg _

theorem wordEvent_scan (rev : Bool) (P : (Fin (n+1) → Ω) → Prop) :
    wordEvent w (n+1) P =
      ∑ t, w t * wordEvent w n (fun a => P (scanWord rev t a)) := by
  cases rev
  · exact word_sum_succ w n (fun a => eventFlag (P a))
  · exact word_sum_snoc w n (fun a => eventFlag (P a))

variable [Fintype V] (s : Finset ℝ) (δ : ℝ)

theorem tossMass_flag (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (v : V) : (∑ t : Toss V s, tossMass V s δ t * eventFlag (t.1 = some v)) = δ := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, tossMass_site V s hs h1]
  rw [Fintype.sum_option]
  simp [eventFlag]

/-- Conditional on a fixed boundary letter, one may factor out its site test. -/
theorem wordEvent_letter (t : Toss V s) (v : V) (P : (Fin n → Toss V s) → Prop) :
    wordEvent (tossMass V s δ) n (fun a => t.1 = some v ∧ P a) =
      eventFlag (t.1 = some v) * wordEvent (tossMass V s δ) n P := by
  by_cases h : t.1 = some v <;> simp [wordEvent, eventFlag, h]

end
end IsingStability.Stopped
