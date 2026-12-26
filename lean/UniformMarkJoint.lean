import UniformMarkPath
import UniformMarkPartition

/-! # Joint raw mark measures with arbitrary terminal dependence -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


abbrev Joint (A : Type) :=
  ∀ n : ℕ, (Fin n → A) → (Bool → Spin A) → Measure (Fin n → Mark)

variable {A : Type} [Fintype A] [DecidableEq A] (p : A → Spin A → ℝ)
    (depth : A → ℕ) (k : ℕ) (x : A) (t : ℝ)

def Marginal (Q : Joint A) : Prop :=
  ∀ n u, (∑ U, Q n u U) = ENNReal.ofReal (orderedClockMass A t n) • law n

def Legal (Q : Joint A) : Prop :=
  ∀ n u U, ∀ᵐ v ∂(Q n u U), rawHistory p depth k u (fun i => (v i).val) U

def terminal (Q : Joint A) (n : ℕ) : ℝ :=
  ∑ u, terminalMoment x (fun U => (Q n u U Set.univ).toReal)

def Window (y : ℝ) : Prop :=
  ∃ Q : Joint A, Marginal t Q ∧ Legal p depth k Q ∧ HasSum (terminal x Q) y

def project (s : Finset ℝ) (h1 : 1 ∈ s) (Q : Joint A) : ClockJoint A s :=
  fun n u m U => (Q n u U (fibre s h1 m)).toReal

variable (Q : Joint A) (hm : Marginal t Q) (n : ℕ) (u : Fin n → A)
    (U : Bool → Spin A) (E : Set (Fin n → Mark))

include hm

theorem total :
    (∑ W, Q n u W E) = ENNReal.ofReal (orderedClockMass A t n) * law n E := by
  rw [← sum_apply,hm,smul_apply,smul_eq_mul]

theorem finite : Q n u U E ≠ ∞ := by
  refine ne_of_lt ((Finset.single_le_sum (f := fun W => Q n u W E)
    (fun _ _ => bot_le) (Finset.mem_univ U)).trans_lt ?_)
  rw [total t Q hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem total_real (ht : 0 ≤ t) :
    (∑ W, (Q n u W E).toReal) = orderedClockMass A t n * (law n E).toReal := by
  rw [← ENNReal.toReal_sum (fun W _ => finite t Q hm n u W E),total t Q hm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by unfold orderedClockMass; positivity)]

theorem real_rectangles (ht : 0 ≤ t) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ 1) (hab : ∀ i, a i ≤ b i) :
    (∑ W, (Q n u W {v | ∀ i, (v i).val ∈ Set.Ioc (a i) (b i)}).toReal) =
      orderedClockMass A t n * ∏ i, (b i-a i) := by
  rw [total_real t Q hm n u _ ht,rectangles a b ha hb,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (hab i)),
    ENNReal.toReal_ofReal (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (hab i)))]

end UniformMark
end
end IsingStability.Stopped
