import SingleFlipBound

/-!
# Equation (4.10) for the full classical-quantum pair space

The indexed form allows repeated pairs. In particular it works directly
on both subspaces of the stopped system, with their zero extensions.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem push_compose {I U V W : Type} [Fintype I] [Fintype U] [AddCommGroup W] [Module ℝ W]
    (f : U → V) (g : I → U) (y : I → W) :
    push f (push g y) = push (f ∘ g) y := by
  rw [← sum_atom y, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push_atom, push_atom, push_atom]
  rfl

variable {C S W I : Type} [Fintype C] [Fintype S] [Fintype W] [Fintype I]
    [DecidableEq C] [DecidableEq S] [DecidableEq W]

def marginalGap (u v : Label C S → Block W) (A : Block (Label C S × W)) : ℝ :=
  ‖matrixTrace _ ((packBlocks u - packBlocks v) * A)‖

omit [DecidableEq W] in
theorem marginalGap_eq (u v : Label C S → Block W) (A : Block (Label C S × W)) :
    marginalGap u v A = ‖cqTest A u - cqTest A v‖ := by
  rw [marginalGap, Matrix.sub_mul, map_sub]
  rfl

theorem trace_telescope_indexed (f : I → Label C S × Label C S) (y : I → Block W)
    (hy : ∀ z, psd (y z)) (A : Block (Label C S × W)) :
    marginalGap (push (Prod.fst ∘ f) y) (push (Prod.snd ∘ f) y) A ≤
      ∑ z, (matrixTrace W (y z)).re * ∑ i ∈ diffFin (f z).1 (f z).2, xOsc i A := by
  rw [marginalGap_eq, cqTest_push, cqTest_push, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ =>
    cqTest_pair_bound A _ (hy z) (f z).1 (f z).2)

/-- The unrestricted paired-block version in the manuscript. -/
theorem block_trace_telescope (y : Full (Spin C) (Spin S) → Block W)
    (hy : ∀ z, psd (y z)) (A : Block (Label C S × W)) :
    ‖matrixTrace _ ((packBlocks (push Prod.fst y) - packBlocks (push Prod.snd y)) * A)‖ ≤
      ∑ z, (matrixTrace W (y z)).re * ∑ i ∈ diffFin z.1 z.2, xOsc i A :=
  trace_telescope_indexed id y hy A

end
end IsingStability.Stopped
