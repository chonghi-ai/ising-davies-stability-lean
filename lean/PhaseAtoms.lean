import ClockLawJoint
import MarkedLaw

/-!
# Signed spin moments of joint clock windows

The two terminal arrays need not be ordered. Even a different joint
law at each observation time, side and initial sign is enough. An
exterior influence costs at most two in a signed spin observable.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [DecidableEq A] [Fintype A] (s : Finset ℝ) (p : A → Spin A → ℝ)
    (depth : A → ℕ) (k : ℕ) (x : A) (b : Bool)

def signedMoment (q : (Bool → Spin A) → ℝ) : ℝ := ∑ U, q U * spinSign (U b x)

theorem signed_atom_error (q : (Bool → Spin A) → ℝ) (hq : ∀ U, 0 ≤ q U)
    {n : ℕ} (w : Fin n → Toss A s) (hs : ∀ U, 0 < q U → localHistory s p depth k w U) :
    |signedMoment x b q - (∑ U, q U) * spinSign (periodicEnds s p w b x)| ≤
      (∑ U, q U) * (2 * eventFlag (exteriorInfluence s p depth k x w)) := by
  rw [signedMoment,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hq U)]
  rcases (hq U).eq_or_lt with hu|hu
  · rw [← hu,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hu.le
  by_cases he : U b x = periodicEnds s p w b x
  · rw [he,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (eventFlag_nonneg _)
  · have hi : exteriorInfluence s p depth k x w := ⟨U,hs U hu,b,he⟩
    rw [show eventFlag (exteriorInfluence s p depth k x w) = 1 from ite_eq_left hi]
    unfold spinSign
    split <;> split <;> norm_num

def SignedWindow (t y : ℝ) : Prop :=
  ∃ q : ClockJoint A s,
    (∀ n u m U, 0 ≤ q n u m U) ∧ ClockMarginals s t q ∧ ClockSupport s p depth k q ∧
    HasSum (fun n => ∑ u, ∑ m, signedMoment x b (q n u m)) y

theorem signed_word_error [Nonempty A] (hp : ∀ i σ, p i σ ∈ s)
    (q : ClockJoint A s) (t : ℝ) (hq : ∀ n u m U, 0 ≤ q n u m U)
    (hm : ClockMarginals s t q) (hl : ClockSupport s p depth k q) (n : ℕ) :
    let r := (Fintype.card A : ℝ)
    |(∑ u, ∑ m, signedMoment x b (q n u m)) -
      poissonWeight (r*t) n * ∑ w : Fin n → Toss A s,
        wordMass (tossMass A s (1/r)) w * spinSign (periodicEnds s p w b x)| ≤
      2 * (poissonWeight (r*t) n *
        wordEvent (tossMass A s (1/r)) n (exteriorInfluence s p depth k x)) := by
  dsimp only
  rw [← clockEncode_average s t (fun w => spinSign (periodicEnds s p w b x)),wordEvent,
    ← clockEncode_average s t (fun w => eventFlag (exteriorInfluence s p depth k x w)),
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← (clockMarginals_iff s q t).mp hm n u m,mul_left_comm]
  apply signed_atom_error s p depth k x b _ (hq n u m)
  intro U hu
  obtain ⟨v,hv,hU⟩ := hl n u m U hu
  exact (rawHistory_iff_local s p depth k hp u v m hv U).mp hU

end
end IsingStability.Stopped
