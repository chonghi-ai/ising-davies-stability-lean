import CoherentGibbs

/-! # Two opposite boundary vectors over a common law

For distinct basis vectors u(x),v(x) the sum of the diagonal and the
off-diagonal ensemble equals the average of the projectors onto
(e_{u(x)} + e_{v(x)}) / √2. The difference corresponds to the minus sign.
The same involution at every x is used to attain both trace norms.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {U X : Type} [Fintype U] [DecidableEq U] [Fintype X]
    (p : X → ℝ) (u v : X → U)

def pairedDiagonal : Block U :=
  (1/2 : ℝ) • (pairedEnsemble p u u + pairedEnsemble p v v)

def pairedOff : Block U :=
  (1/2 : ℝ) • (pairedEnsemble p u v + pairedEnsemble p v u)

omit [Fintype U] in
theorem paired_pinch (hne : ∀ x, u x ≠ v x) :
    DephasingExample.pinch U (pairedDiagonal p u v + pairedOff p u v) =
      pairedDiagonal p u v := by
  simp only [pairedDiagonal,pairedOff,map_add,map_smul,pairedEnsemble_self_pinch,
    pairedEnsemble_pinch p u v hne,pairedEnsemble_pinch p v u (fun x => (hne x).symm),
    add_zero,smul_zero]

theorem paired_diagonal_state (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) :
    IsState (pairedDiagonal p u v) := by
  have hu := pairedEnsemble_state p u hp hn
  have hv := pairedEnsemble_state p v hp hn
  refine ⟨psd_smul (by norm_num) (psd_add hu.1 hv.1),?_⟩
  rw [pairedDiagonal,map_smul,map_add,hu.2,hv.2,Complex.real_smul]
  norm_num

theorem paired_off_trace (hne : ∀ x, u x ≠ v x) : matrixTrace U (pairedOff p u v) = 0 := by
  rw [pairedOff,map_smul,map_add,pairedEnsemble_trace p u v hne,
    pairedEnsemble_trace p v u (fun x => (hne x).symm),add_zero,smul_zero]

variable (f : U ≃ U) (hf : Function.Involutive f) (hs : ∀ x, f (u x) = v x)

include hf hs in
theorem paired_diagonal_right : pairedDiagonal p u v * pauliX f = pairedOff p u v := by
  have ht (x : X) : f (v x) = u x := by rw [← hs x,hf]
  simp only [pairedDiagonal,pairedOff,Matrix.smul_mul,Matrix.add_mul,pairedEnsemble,
    Matrix.sum_mul,paired_unit_right,hs,ht]

include hf hs in
theorem paired_diagonal_left : pauliX f * pairedDiagonal p u v = pairedOff p u v := by
  have ht (x : X) : f (v x) = u x := by rw [← hs x,hf]
  rw [pairedOff,add_comm]
  simp only [pairedDiagonal,Matrix.mul_smul,Matrix.mul_add,pairedEnsemble,
    Matrix.mul_sum,paired_unit_left f hf,hs,ht]

include hf hs in
theorem paired_signs [Nonempty U] (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hne : ∀ x, u x ≠ v x) :
    IsState (pairedDiagonal p u v + pairedOff p u v) ∧
    IsState (pairedDiagonal p u v - pairedOff p u v) ∧
    (pairedDiagonal p u v + pairedOff p u v) * (pairedDiagonal p u v - pairedOff p u v) = 0 ∧
    traceNorm (pairedOff p u v) = 1 := by
  let D := pairedDiagonal p u v
  let P := pauliX f
  have hd := paired_diagonal_state p u v hp hn
  obtain ⟨hh,hi⟩ := pauliX_symmetry f hf
  have hr : D * P = pairedOff p u v := paired_diagonal_right p u v f hf hs
  have hc : P * D = D * P := (paired_diagonal_left p u v f hf hs).trans hr.symm
  have ht : matrixTrace U (D * P) = 0 := by rw [hr,paired_off_trace p u v hne]
  rw [← hr]
  refine ⟨sector_plus_state D P hd hh hi hc ht,sector_minus_state D P hd hh hi hc ht,
    sector_orthogonal D P hi hc,?_⟩
  have hx := sector_distance D P hd hh hi hc ht
  rw [show D + D * P - (D - D * P) = (2 : ℝ) • (D * P) by rw [two_smul]; abel,
    traceNorm_smul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hx
  linarith

omit [Fintype U] in
theorem paired_expansion :
    pairedDiagonal p u v + pairedOff p u v =
    ∑ x, (p x / 2) • (Matrix.single (u x) (u x) 1 + Matrix.single (v x) (v x) 1 +
      (Matrix.single (u x) (v x) 1 + Matrix.single (v x) (u x) 1)) := by
  simp only [pairedDiagonal,pairedOff,pairedEnsemble,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show p x / 2 = 1/2 * p x by ring, mul_smul]
  simp only [smul_add]

end
end IsingStability.Stopped

