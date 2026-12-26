import RecheckSharp
import BallGeneratorRelabel

/-! # Removing a one-dimensional amplification -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] [DecidableEq V] (D : EndBlock V)

def dropUnit (W : Type) : Unit × W ≃ W where
  toFun := Prod.snd
  invFun v := ((),v)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dropUnit_invariant (P : Block (Unit × V)) :
    traceNorm (D (relabelBlock (dropUnit V) P)) = traceNorm (amp Unit D P) := by
  have he : D (relabelBlock (dropUnit V) P) =
      relabelBlock (dropUnit V) (amp Unit D P) := by
    ext x y
    rfl
  rw [he,traceNorm_relabel]

theorem trace_in_diamond : traceBall D ⊆ diamondBall D := by
  rintro _ ⟨M,hm,rfl⟩
  refine ⟨Unit,inferInstance,inferInstance,relabelBlock (dropUnit V).symm M,
    (traceNorm_relabel _ _).trans_le hm,?_⟩
  rw [← dropUnit_invariant ]
  rfl

theorem dropUnit_attains (P : Block (Unit × V)) (hP : IsState P) (hp : P * P = P)
    (hs : traceNorm (amp Unit D P) = diamondSize D)
    (hm : IsGreatest (diamondBall D) (diamondSize D)) :
    let ρ := relabelBlock (dropUnit V) P
    IsState ρ ∧ ρ * ρ = ρ ∧ traceNorm (D ρ) = diamondSize D ∧
      IsGreatest (traceBall D) (diamondSize D) := by
  let ρ := relabelBlock (dropUnit V) P
  have hρ := isState_relabel (dropUnit V) P hP
  have ht := (dropUnit_invariant D P).trans hs
  refine ⟨hρ,?_,ht,⟨ρ,(traceNorm_state _ hρ).le,ht⟩,fun _ hx => hm.2 (trace_in_diamond D hx)⟩
  rw [← relabelBlock_mul,hp]

end
end IsingStability.Stopped
