import WindowCylinder

/-!
# The exact finite state of a local transcript

After each word, retain the set of all attainable terminal pairs.
A null letter acts as the identity because the exterior is already free.
The two cylinder events are observables of this finite state.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev ClockStates (A : Type) := Set (Bool → Spin A)

variable {A : Type} [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ)

def clockStart : ClockStates A := {U | ∀ x, depth x < k → ∀ b, U b x = b}

def clockNext (i : Option A) (v : ℝ) (S : ClockStates A) : ClockStates A :=
  match i with
  | none => S
  | some j => {U | ∃ W ∈ S, ∀ x, depth x < k → ∀ b,
      U b x = heatRing p (some j) v (W b) x}

variable {n : ℕ}

def clockStates (a : Fin n → Toss A s) : ClockStates A :=
  {U | localHistory s p depth k a U}

theorem clockStates_free (a : Fin n → Toss A s) (W U : Bool → Spin A)
    (hW : W ∈ clockStates s p depth k a)
    (ha : ∀ x, depth x < k → ∀ b, U b x = W b x) :
    U ∈ clockStates s p depth k a := by
  change localHistory s p depth k a W at hW
  change localHistory s p depth k a U
  cases n with
  | zero => exact fun x hx b => (ha x hx b).trans (hW x hx b)
  | succ n =>
    rw [localHistory] at hW ⊢
    obtain ⟨V,hV,h⟩ := hW
    exact ⟨V,hV,fun x hx b => (ha x hx b).trans (h x hx b)⟩

theorem clockStates_snoc (a : Fin n → Toss A s) (t : Toss A s) :
    clockStates s p depth k (Fin.snoc a t) =
      clockNext p depth k t.1 (Midpoint.mark s t.2.val) (clockStates s p depth k a) := by
  ext U
  change localHistory s p depth k (Fin.snoc a t) U ↔ _
  rw [localHistory_snoc]
  cases t.1 with
  | some _ => rfl
  | none =>
    constructor
    · rintro ⟨W,hW,ha⟩
      exact clockStates_free s p depth k a W U hW ha
    · exact fun h => ⟨U,h,fun _ _ _ => rfl⟩

def clockTest (x : A) (upper : Bool) (S : ClockStates A) : ℝ :=
  eventFlag (if upper then ∃ U ∈ S, U true x ≠ U false x
             else ∀ U ∈ S, U true x ≠ U false x)

theorem clockTest_eval (x : A) (upper : Bool) (a : Fin n → Toss A s) :
    clockTest x upper (clockStates s p depth k a) =
      cylinderResponse s p depth k x upper n a := rfl

end
end IsingStability.Stopped

