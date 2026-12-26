import MSWSymmetric

/-! # Existence of a positive real eigenvalue, without any gap estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Matrix
theorem positive_trace_eigen {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (hs : A.IsHermitian) (ht : 0 < A.trace) :
    ∃ (r : ℝ) (v : V → ℝ), 0 < r ∧ v ≠ 0 ∧ A *ᵥ v = r • v := by
  have hex : ∃ i, 0 < hs.eigenvalues i := by
    by_contra! hn
    rw [hs.trace_eq_sum_eigenvalues] at ht
    exact ht.not_ge (Finset.sum_nonpos fun i _ => hn i)
  obtain ⟨i,hi⟩ := hex
  exact ⟨_,_,hi,(WithLp.ofLp_eq_zero 2).ne.2
    (hs.eigenvectorBasis.orthonormal.ne_zero i),hs.mulVec_eigenvectorBasis i⟩

variable {d L : ℕ} (J β : ℝ)

theorem reversible_forward (v : Spin (TorusSite d L) → ℝ) (x : Spin (TorusSite d L)) :
    Real.sqrt (gibbsProb J 0 β x) * (reversibleMatrix d L J β *ᵥ v) x =
      mswNegForward d L (β*J) (fun y => Real.sqrt (gibbsProb J 0 β y) * v y) x := by
  simp only [mulVec,dotProduct,reversibleMatrix,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,msw_rate]
  have hp := Real.sqrt_pos.mpr (gibbsProb_pos J 0 β x)
  field_simp

theorem msw_positive_eigen (d : ℕ) (hl : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ (mswNegForward d L (β*J)).HasEigenvalue r := by
  obtain ⟨r,v,hr,hv,he⟩ := positive_trace_eigen (reversibleMatrix d L J β)
    (reversible_symmetric hl J β) (reversible_trace_pos hl J β)
  let w := fun y => Real.sqrt (gibbsProb J 0 β y) * v y
  have hn : w ≠ 0 := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hv
    exact Function.ne_iff.mpr ⟨y,mul_ne_zero (Real.sqrt_pos.mpr (gibbsProb_pos _ _ _ _)).ne' hy⟩
  refine ⟨r,hr,Module.End.hasEigenvalue_iff.mpr ?_⟩
  have hw : w ∈ (mswNegForward d L (β*J)).eigenspace r := by
    apply Module.End.mem_eigenspace_iff.mpr
    funext x
    unfold w
    rw [← reversible_forward, he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  intro ha
  rw [ha] at hw
  exact hn hw

end
end IsingStability.Stopped

