import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum

/-!
# Site labels for the stopped Ising coupling

Here C indexes the core sites and S indexes both shared layers. A surviving
pair has two independent core labels and just one shared label. The shared
spins may change. A first exit occurs precisely when a write at a shared
site produces different bits. The exit test is independent of the law of
the mark and of the state of the quantum exterior.
-/

set_option autoImplicit false
namespace IsingStability.Stopped

abbrev Spin (A : Type) := A → Bool

def splitSpin (C S : Type) : Spin (Sum C S) ≃ (Spin C × Spin S) :=
  Equiv.sumArrowEquivProdArrow C S Bool

/-- The reduced labels parametrize exactly the full pairs in the good set. -/
def goodLabels (C S : Type) :
    ((Spin C × Spin C) × Spin S) ≃
      {p : Spin (Sum C S) × Spin (Sum C S) // ∀ s, p.1 (.inr s) = p.2 (.inr s)} where
  toFun x := ⟨((splitSpin C S).symm (x.1.1, x.2), (splitSpin C S).symm (x.1.2, x.2)),
    fun _ => rfl⟩
  invFun p := (((splitSpin C S p.1.1).1, (splitSpin C S p.1.2).1), (splitSpin C S p.1.1).2)
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      cases i <;> rfl
    · funext i
      cases i with
      | inl => rfl
      | inr s => exact p.property s

variable {C S : Type}

@[simp] theorem goodLabels_fst (c d : Spin C) (s : Spin S) :
    (goodLabels C S ((c, d), s)).val.1 = (splitSpin C S).symm (c, s) := rfl

@[simp] theorem goodLabels_snd (c d : Spin C) (s : Spin S) :
    (goodLabels C S ((c, d), s)).val.2 = (splitSpin C S).symm (d, s) := rfl

theorem same_shared_iff (x y : Spin C × Spin S) :
    (∀ s, (splitSpin C S).symm x (.inr s) = (splitSpin C S).symm y (.inr s)) ↔
      x.2 = y.2 :=
  ⟨fun h => funext h, fun h s => congrFun h s⟩

section Write
variable [DecidableEq C] [DecidableEq S]

/-- Write one bit in the appropriate component of a split configuration. -/
def writeSpin (i : Sum C S) (x : Spin C × Spin S) (a : Bool) : Spin C × Spin S :=
  match i with
  | .inl j => (Function.update x.1 j a, x.2)
  | .inr j => (x.1, Function.update x.2 j a)

@[simp] theorem writeSpin_inl (i : C) (x : Spin C × Spin S) (a : Bool) :
    writeSpin (.inl i) x a = (Function.update x.1 i a, x.2) := rfl

@[simp] theorem writeSpin_inr (i : S) (x : Spin C × Spin S) (a : Bool) :
    writeSpin (.inr i) x a = (x.1, Function.update x.2 i a) := rfl

theorem writeSpin_full (i : Sum C S) (x : Spin C × Spin S) (a : Bool) :
    (splitSpin C S).symm (writeSpin i x a) =
      Function.update ((splitSpin C S).symm x) i a := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    cases i with
    | inl k => exact Function.update_self k a x.1
    | inr k => exact Function.update_self k a x.2
  rw [Function.update_of_ne h]
  cases i <;> cases j
  · exact Function.update_of_ne (fun h' => h (congrArg Sum.inl h')) a x.1
  · rfl
  · rfl
  · exact Function.update_of_ne (fun h' => h (congrArg Sum.inr h')) a x.2

theorem splitSpin_update (i : Sum C S) (x : Spin (Sum C S)) (a : Bool) :
    splitSpin C S (Function.update x i a) = writeSpin i (splitSpin C S x) a := by
  apply (splitSpin C S).symm.injective
  rw [writeSpin_full, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] theorem writeSpin_core (i : C) (c d : Spin C) (s : Spin S) (a b : Bool) :
    (writeSpin (.inl i) (c, s) a).2 = (writeSpin (.inl i) (d, s) b).2 := rfl

@[simp] theorem writeSpin_shared (i : S) (c d : Spin C) (s : Spin S) (a b : Bool) :
    (writeSpin (.inr i) (c, s) a).2 = (writeSpin (.inr i) (d, s) b).2 ↔ a = b := by
  change Function.update s i a = Function.update s i b ↔ _
  constructor
  · intro h
    simpa only [Function.update_self] using congrFun h i
  · rintro rfl
    rfl

theorem writeSpin_good_iff (i : Sum C S) (c d : Spin C) (s : Spin S) (a b : Bool) :
    (writeSpin i (c, s) a).2 = (writeSpin i (d, s) b).2 ↔ i.isRight = false ∨ a = b := by
  cases i with
  | inl j => exact iff_of_true (writeSpin_core j c d s a b) (Or.inl rfl)
  | inr j =>
    rw [writeSpin_shared]
    simp

theorem writeSpin_exit_iff (i : Sum C S) (c d : Spin C) (s : Spin S) (a b : Bool) :
    (writeSpin i (c, s) a).2 ≠ (writeSpin i (d, s) b).2 ↔ i.isRight = true ∧ a ≠ b := by
  rw [Ne, writeSpin_good_iff, not_or]
  simp

end Write

section Transport
variable {B : Type}

/-- A partition may be given by a chart from core and shared sites. -/
def chartSpin (e : Sum C S ≃ B) : Spin B ≃ (Spin C × Spin S) :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans (splitSpin C S)

@[simp] theorem chartSpin_core (e : Sum C S ≃ B) (x : Spin B) (j : C) :
    (chartSpin e x).1 j = x (e (.inl j)) := rfl

@[simp] theorem chartSpin_shared (e : Sum C S ≃ B) (x : Spin B) (j : S) :
    (chartSpin e x).2 j = x (e (.inr j)) := rfl

/-- Updating the physical site gives exactly the componentwise write. -/
theorem chartSpin_update [DecidableEq B] [DecidableEq C] [DecidableEq S]
    (e : Sum C S ≃ B) (i : Sum C S) (x : Spin B) (a : Bool) :
    chartSpin e (Function.update x (e i) a) = writeSpin i (chartSpin e x) a := by
  change splitSpin C S (Function.update x (e i) a ∘ e) =
    writeSpin i (splitSpin C S (x ∘ e)) a
  rw [Function.update_comp_eq_of_injective x e.injective, splitSpin_update]

/-- The correspondence is also valid when the partition is a core predicate
on the original ball. Every site outside the core is in the common label. -/
def partitionSpin (P : B → Prop) [DecidablePred P] :
    Spin B ≃ (Spin {i // P i} × Spin {i // ¬ P i}) :=
  chartSpin (Equiv.sumCompl P)

theorem partition_shared_iff (P : B → Prop) [DecidablePred P] (x y : Spin B) :
    (partitionSpin P x).2 = (partitionSpin P y).2 ↔ ∀ i, ¬ P i → x i = y i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    exact funext fun i => h i.val i.property

/-- Test the good set directly on the two physical configurations, using the
same site chart for both. This requires only agreement before the update. -/
theorem chartSpin_good_iff [DecidableEq B] [DecidableEq C] [DecidableEq S]
    (e : Sum C S ≃ B) (i : Sum C S) (x y : Spin B)
    (h : ∀ j, x (e (.inr j)) = y (e (.inr j))) (a b : Bool) :
    (∀ j, Function.update x (e i) a (e (.inr j)) =
          Function.update y (e i) b (e (.inr j))) ↔ i.isRight = false ∨ a = b := by
  have hs : (chartSpin e x).2 = (chartSpin e y).2 := funext h
  change (∀ j, (chartSpin e (Function.update x (e i) a)).2 j =
    (chartSpin e (Function.update y (e i) b)).2 j) ↔ _
  rw [← funext_iff, chartSpin_update, chartSpin_update]
  generalize chartSpin e x = X at hs ⊢
  generalize chartSpin e y = Y at hs ⊢
  obtain ⟨c,s⟩ := X
  obtain ⟨d,t⟩ := Y
  change s = t at hs
  subst t
  exact writeSpin_good_iff i c d s a b

end Transport

section Finite
variable (C S : Type) [DecidableEq C] [DecidableEq S] [Fintype C] [Fintype S]

/-- The core is counted twice and the common layers only once. -/
theorem goodLabels_card
    [Fintype {p : Spin (Sum C S) × Spin (Sum C S) //
      ∀ s, p.1 (.inr s) = p.2 (.inr s)}] :
    Fintype.card {p : Spin (Sum C S) × Spin (Sum C S) //
      ∀ s, p.1 (.inr s) = p.2 (.inr s)} =
    2 ^ (2 * Fintype.card C + Fintype.card S) := by
  rw [← Fintype.card_congr (goodLabels C S)]
  simp only [Fintype.card_prod, Spin, Fintype.card_fun, Fintype.card_bool,
    Nat.two_mul, Nat.pow_add]

end Finite
end IsingStability.Stopped
