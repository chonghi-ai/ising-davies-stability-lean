import LocalPerturbation
import FlipObservable

/-!
# Transport of single-site oscillations to a common spin basis

The three-register basis depends on the centre. Pulling a single global
observable back to this basis preserves the operator norm, and intertwines
the X conjugation at a ball site with the corresponding global flip.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

section Relabel
open WithLp
variable {A B : Type} (e : A ≃ B)

theorem relabelBlock_hermitian {M : Block A} (hM : M.IsHermitian) :
    (relabelBlock e M).IsHermitian := by
  rw [Matrix.IsHermitian, relabelBlock_adjoint, hM.eq]

variable [Fintype A] [Fintype B]

theorem relabelBlock_mulVec (M : Block A) (v : B → ℂ) :
    ((relabelBlock e M).mulVec v) ∘ e = M.mulVec (v ∘ e) := by
  funext a
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, relabelBlock_apply,
    Equiv.symm_apply_apply]
  apply Fintype.sum_equiv e.symm
  intro i
  rw [Equiv.apply_symm_apply]

theorem relabelVec_norm (v : B → ℂ) : ‖toLp 2 (v ∘ e)‖ = ‖toLp 2 v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable [DecidableEq A] [DecidableEq B]

theorem relabelBlock_norm_le (M : Block A) : ‖relabelBlock e M‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (relabelBlock e M)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖toLp 2 ((relabelBlock e M).mulVec v)‖ ≤ ‖M‖ * ‖toLp 2 (ofLp v)‖
  rw [← relabelVec_norm e ((relabelBlock e M).mulVec v), relabelBlock_mulVec,
    ← relabelVec_norm e (ofLp v)]
  exact Matrix.l2_opNorm_mulVec M _

theorem relabelBlock_norm (M : Block A) : ‖relabelBlock e M‖ = ‖M‖ := by
  refine le_antisymm (relabelBlock_norm_le e M) ?_
  have h := relabelBlock_norm_le e.symm (relabelBlock e M)
  have he : relabelBlock e.symm (relabelBlock e M) = M := by
    ext i j
    simp [relabelBlock_apply]
  rwa [he] at h

end Relabel

section Full
variable {V : Type} [DecidableEq V]

def fullFlip (i : V) : Spin V ≃ Spin V where
  toFun σ := Function.update σ i (!(σ i))
  invFun σ := Function.update σ i (!(σ i))
  left_inv σ := by simp
  right_inv σ := by simp

theorem fullFlip_involutive (i : V) : Function.Involutive (fullFlip i) :=
  (fullFlip i).left_inv

variable [Fintype V]

def fullX (i : V) (O : Block (Spin V)) : ℝ :=
  ‖pauliX (fullFlip i) * O * pauliX (fullFlip i) - O‖

def fullZ (i : V) (O : Block (Spin V)) : ℝ :=
  ‖pauliZ (fun σ : Spin V => σ i) * O * pauliZ (fun σ : Spin V => σ i) - O‖

def fullQ (i : V) (O : Block (Spin V)) : ℝ := fullX i O + fullZ i O

theorem fullX_nonneg (i : V) (O : Block (Spin V)) : 0 ≤ fullX i O := norm_nonneg _

theorem fullZ_nonneg (i : V) (O : Block (Spin V)) : 0 ≤ fullZ i O := norm_nonneg _

theorem fullQ_nonneg (i : V) (O : Block (Spin V)) : 0 ≤ fullQ i O :=
  add_nonneg (fullX_nonneg i O) (fullZ_nonneg i O)

theorem fullX_le_fullQ (i : V) (O : Block (Spin V)) : fullX i O ≤ fullQ i O :=
  le_add_of_nonneg_right (fullZ_nonneg i O)

end Full

section Chart
variable {C S E V : Type} (e : Vertex C S E ≃ V)

def ballChart : Basis3 C S E ≃ Spin V :=
  (chart3 C S E).trans (Equiv.arrowCongr e (Equiv.refl Bool))

theorem ballChart_apply (x : Basis3 C S E) (v : V) :
    ballChart e x v = chart3 C S E x (e.symm v) := rfl

theorem ballChart_inside (x : Basis3 C S E) (i : C ⊕ S) :
    ballChart e x (e (.inl i)) = bit i x.1 := by
  rw [ballChart_apply, Equiv.symm_apply_apply, chart_inside]

variable [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]

theorem ballChart_flip (k : Vertex C S E) (x : Basis3 C S E) :
    ballChart e (physicalFlip k x) = fullFlip (e k) (ballChart e x) := by
  funext v
  change ballChart e (physicalFlip k x) v =
    Function.update (ballChart e x) (e k) (!(ballChart e x (e k))) v
  rw [ballChart_apply, physicalFlip_chart, Function.update_apply, Function.update_apply,
    ballChart_apply, ballChart_apply, Equiv.symm_apply_apply]
  simp only [Equiv.symm_apply_eq]

variable [Fintype C] [Fintype S] [Fintype E] [Fintype V]

theorem chart_deltaX (O : Block (Spin V)) (i : C ⊕ S) :
    deltaX i (relabelBlock (ballChart e).symm O) =
      relabelBlock (ballChart e).symm
        (pauliX (fullFlip (e (.inl i))) * O * pauliX (fullFlip (e (.inl i))) - O) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  rw [deltaX, Matrix.sub_apply, siteX_conjugate, relabelBlock_apply, relabelBlock_apply,
    relabelBlock_apply, Matrix.sub_apply, pauliX, rowFlip_sandwich _ (fullFlip_involutive _),
    one_mul, mul_one]
  simp only [Equiv.symm_symm, ← ballChart_flip]
  rfl

theorem chart_xOsc (O : Block (Spin V)) (i : C ⊕ S) :
    xOsc i (relabelBlock (ballChart e).symm O) = fullX (e (.inl i)) O := by
  rw [xOsc, chart_deltaX, relabelBlock_norm]
  rfl

end Chart
end
end IsingStability.Stopped
