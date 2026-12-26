import TriDimension

/-! # Full induced trace norm of each amplification and exact qubit minimality -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L) (A : Type) [Fintype A] [DecidableEq A]

theorem below_threshold (ha : Fintype.card A < minDim d L J) (t : ℝ) (ht : 0 ≤ t) :
    traceSize (ampGen A (errorMap J h i t)) < diamondSize (errorMap J h i t) := by
  rw [minDim] at ha
  split at ha
  · rename_i hx
    obtain ⟨rfl,rfl,hJ⟩ := hx
    obtain ⟨C,h0,hc,hu⟩ := too_small J h A i hJ (by omega) t ht
    exact (traceSize_le (ampGen A (errorMap J h i t)) C h0 (fun M => hu M)).trans_lt hc
  have h0 : traceSize (ampGen A (errorMap J h i t)) ≤ 0 := by
    apply traceSize_le _ _ le_rfl
    intro M
    have hz : ampGen A (errorMap J h i t) M = 0 := by
      ext x
      have hi := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨x.1⟩)
      omega
    rw [hz,traceNorm_zero,zero_mul]
  exact h0.trans_lt (diamond_pos J h i t ht)

theorem size_of_attains (t : ℝ) (ht : 0 ≤ t) (ha : Attains J h i A t) :
    traceSize (ampGen A (errorMap J h i t)) = diamondSize (errorMap J h i t) := by
  obtain ⟨M,hm,he⟩ := ha
  have hu := zeroBath_diamond_max J h i t ht
  have hb : IsGreatest (traceBall (ampGen A (errorMap J h i t))) (diamondSize (errorMap J h i t)) := by
    refine ⟨⟨M,hm,he⟩,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    rw [errorMap,zeroBath_diamond_exact J h i t ht]
    exact hu.2 ⟨A,inferInstance,inferInstance,Y,hy,rfl⟩
  exact hb.csSup_eq

theorem amp_iff (hd : 1 ≤ d) (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    traceSize (ampGen A (errorMap J h i t)) = diamondSize (errorMap J h i t) ↔
      minDim d L J ≤ Fintype.card A := by
  constructor
  · intro he
    exact le_of_not_gt (fun ha => (below_threshold J h i A ha t ht).ne he)
  exact fun hm => size_of_attains J h i A t ht ((attains_iff J h i A hd hl t ht).mpr hm)

theorem qubit_minimal (j : TorusSite 1 3) (hJ : J ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    traceSize (errorMap J h j t) < diamondSize (errorMap J h j t) ∧
    IsLeast {n : ℕ | Attains J h j (Fin n) t} 2 ∧
    PureForAll J h j Bool ∧
    (traceSize (ampGen A (errorMap J h j t)) = diamondSize (errorMap J h j t) ↔
       2 ≤ Fintype.card A) := by
  have hm : minDim 1 3 J = 2 := by simp [minDim,hJ]
  refine ⟨strict_size J h j hJ t ht,?_,two_tags J h j Bool (by simp),?_⟩
  · rw [← hm]
    exact least_dim J h j le_rfl le_rfl t ht
  · rw [← hm]
    exact amp_iff J h j A le_rfl le_rfl t ht

end Triangle
end
end IsingStability.Stopped
