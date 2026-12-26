import LocalTranscript

/-!
# Conditional probabilities from the local graphical rules

Condition only on the ordered finite clock word, forgetting its times.
Conditional probabilities can depend on the whole word. Require only
that a forced terminal event have the corresponding probability.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [DecidableEq A] (s : Finset ℝ) (p : A → Spin A → ℝ)
    (depth : A → ℕ) (k : ℕ) (x : A)

def LocalResponse (z : ∀ n : ℕ, (Fin n → Toss A s) → ℝ) : Prop :=
  ∀ n a, z n a ∈ Set.Icc (0:ℝ) 1 ∧
    ∀ v : ℝ, (∀ U, localHistory s p depth k a U →
      eventFlag (U true x ≠ U false x) = v) → z n a = v

variable (z : ∀ n : ℕ, (Fin n → Toss A s) → ℝ)

theorem response_discrepancy (hz : LocalResponse s p depth k x z)
    (n : ℕ) (a : Fin n → Toss A s) :
    |z n a - eventFlag (periodicEnds s p a true x ≠ periodicEnds s p a false x)| ≤
      eventFlag (exteriorInfluence s p depth k x a) := by
  by_cases he : exteriorInfluence s p depth k x a
  · rw [show eventFlag (exteriorInfluence s p depth k x a) = 1 from ite_eq_left he]
    obtain ⟨⟨h₁,h₂⟩,_⟩ := hz n a
    unfold eventFlag
    split <;> rw [abs_le] <;> constructor <;> linarith
  · have hv := (hz n a).2
      (eventFlag (periodicEnds s p a true x ≠ periodicEnds s p a false x))
    have hh : z n a = eventFlag (periodicEnds s p a true x ≠ periodicEnds s p a false x) := by
      apply hv
      intro U hU
      have hm (b : Bool) : U b x = periodicEnds s p a b x := by
        by_contra hb
        exact he ⟨U,hU,b,hb⟩
      rw [hm,hm]
    rw [hh,sub_self,abs_zero]
    exact eventFlag_nonneg _

variable [Fintype A]

def wordResponse (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ a, wordMass (tossMass A s δ) a * z n a

theorem response_error (hz : LocalResponse s p depth k x z)
    (δ : ℝ) (hw : ∀ t, 0 ≤ tossMass A s δ t) (n : ℕ) :
    |wordResponse s z δ n - wordEvent (tossMass A s δ) n
      (fun a => heatRun p s a (fun _ => true) x ≠ heatRun p s a (fun _ => false) x)| ≤
        wordEvent (tossMass A s δ) n (exteriorInfluence s p depth k x) := by
  unfold wordResponse wordEvent
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  have hm := wordMass_nonneg _ hw a
  rw [← mul_sub,abs_mul,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (response_discrepancy s p depth k x z hz n a) hm

end
end IsingStability.Stopped

