import EntropyPinsker
import EntropyForm

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω X : Type} [Fintype Ω] [DecidableEq X] (p : Ω → ℝ) (x : Ω → X)

def mass (a : X) : ℝ := ∑ i, if x i = a then p i else 0
def cond (a : X) (i : Ω) : ℝ := (if x i = a then p i else 0) / mass p x a
def H (f : Ω → ℝ) : ℝ :=
  (∑ i, p i * (f i * Real.log (f i))) - (∑ i, p i * f i) * Real.log (∑ i, p i * f i)
def avg (f : Ω → ℝ) (a : X) : ℝ := ∑ i, cond p x a i * f i

theorem mass_nn (hp : ∀ i, 0 ≤ p i) (a : X) : 0 ≤ mass p x a :=
  Finset.sum_nonneg fun i _ => by split <;> simp [hp i]

theorem atom_le (hp : ∀ i, 0 ≤ p i) (i : Ω) : p i ≤ mass p x (x i) := by
  have ht := Finset.single_le_sum (s := Finset.univ) (f := fun j => if x j = x i then p j else 0)
    (fun j _ => by split <;> simp [hp j]) (Finset.mem_univ i)
  simpa only [ite_true, mass] using ht

theorem cond_nn (hp : ∀ i, 0 ≤ p i) (a : X) (i : Ω) : 0 ≤ cond p x a i :=
  div_nonneg (by split <;> simp [hp i]) (mass_nn p x hp a)

theorem mul_cond (hp : ∀ i, 0 ≤ p i) (a : X) (i : Ω) :
    mass p x a * cond p x a i = if x i = a then p i else 0 := by
  unfold cond
  split
  · subst a
    by_cases hz : p i = 0
    · simp [hz]
    exact mul_div_cancel₀ _ ((lt_of_le_of_ne (hp i) (Ne.symm hz)).trans_le
      (atom_le p x hp i)).ne'
  simp

variable [Fintype X]

theorem mass_sum (g : X → ℝ) :
    ∑ a, mass p x a * g a = ∑ i, p i * g (x i) := by
  simp only [mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem mass_one (hp : ∑ i, p i = 1) : ∑ a, mass p x a = 1 := by
  simpa [hp] using mass_sum p x (fun _ => 1)

theorem cond_sum (hp : ∀ i, 0 ≤ p i) (f : Ω → ℝ) (g : X → ℝ) :
    ∑ a, mass p x a * ((∑ i, cond p x a i * f i) * g a) =
      ∑ i, p i * (f i * g (x i)) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← mul_assoc,mul_cond p x hp]
  rw [Finset.sum_comm]
  simp

end
end IsingStability.Stopped.Ent
