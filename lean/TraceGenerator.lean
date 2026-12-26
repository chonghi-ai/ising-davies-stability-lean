import MatrixCone
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Trace production of the common generator

Differentiate conservation of total trace at time zero from the right.
The common flow may redistribute mass among the shared labels.
-/

set_option autoImplicit false
namespace IsingStability.Stopped

/-- Entrywise right derivatives suffice for the infinitesimal trace identity in Lemma 4.4(b). -/
theorem trace_generator_of_flow {U W : Type} [Fintype U] [Fintype W]
    (D : (U → Matrix W W ℂ) →ₗ[ℝ] (U → Matrix W W ℂ))
    (F : ℝ → (U → Matrix W W ℂ) → (U → Matrix W W ℂ))
    (hder : ∀ z u i j, HasDerivWithinAt (fun t => F t z u i j) (D z u i j) (Set.Ici 0) 0)
    (htp : ∀ (t : ℝ), 0 ≤ t → ∀ z, ∑ u, matrixTrace W (F t z u) = ∑ u, matrixTrace W (z u))
    (z : U → Matrix W W ℂ) : ∑ u, matrixTrace W (D z u) = 0 := by
  have hsum : HasDerivWithinAt (fun t => ∑ u, matrixTrace W (F t z u))
      (∑ u, matrixTrace W (D z u)) (Set.Ici 0) 0 := by
    simp only [matrixTrace_apply]
    refine HasDerivWithinAt.fun_sum (A := fun u t => ∑ i, F t z u i i) (fun u _ => ?_)
    exact HasDerivWithinAt.fun_sum (A := fun i t => F t z u i i) (fun i _ => hder z u i i)
  have hconst : HasDerivWithinAt (fun t => ∑ u, matrixTrace W (F t z u)) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (∑ u, matrixTrace W (z u))).congr_of_mem
      (fun t ht => htp t ht z) (Set.self_mem_Ici)
  exact (hsum.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hconst.derivWithin (uniqueDiffWithinAt_Ici 0))

end IsingStability.Stopped
