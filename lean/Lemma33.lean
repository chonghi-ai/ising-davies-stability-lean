import TorusDefect
import FlowBackward
import MatrixOrder

/-!
# Common propagation on the full torus, for every deleted subfamily

The state generator is used only through its actual trace dual. The
observable and the set of retained indices are arbitrary. The matrix
and its column bound are computed on the full list of supports.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

structure PropagationBounds (D : EndBlock (Spin (TorusSite d L)))
    (M : Matrix (TorusSite d L) (TorusSite d L) ℝ) (m : ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ M i j
  columns : ∀ j, ∑ i, M i j ≤ m
  pointwise : ∀ t : ℝ, 0 ≤ t → ∀ (O : Block (Spin (TorusSite d L))) i,
    fullQ i (EntryFlow.flow (observableDual D) t O) ≤
      ∑ j, propExp M t i j * fullQ j O
  exponential : ∀ t : ℝ, 0 ≤ t → ∀ j, ∑ i, propExp M t i j ≤ Real.exp (m * t)
  total : ∀ t : ℝ, 0 ≤ t → ∀ O, totalQ (EntryFlow.flow (observableDual D) t O) ≤
    Real.exp (m * t) * totalQ O
  monotone : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ i j, propExp M s i j ≤ propExp M t i j

theorem assemble_propagation (D : EndBlock (Spin (TorusSite d L)))
    (M : Matrix (TorusSite d L) (TorusSite d L) ℝ) (m : ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hm : 0 ≤ m) (hc : ∀ j, ∑ i, M i j ≤ m)
    (hp : ∀ t : ℝ, 0 ≤ t → ∀ (O : Block (Spin (TorusSite d L))) i,
      fullQ i (EntryFlow.flow (observableDual D) t O) ≤
        ∑ j, propExp M t i j * fullQ j O) :
    PropagationBounds D M m := by
  refine ⟨hM, hc, hp, propExp_column M hM m hm hc, ?_, propExp_time_mono M hM⟩
  intro t ht O
  exact (Finset.sum_le_sum fun i _ => hp t ht O i).trans
    (propEnvelope_sum M hM m hm hc t ht (fun j => fullQ j O) (fun j => fullQ_nonneg j O))

variable (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))

include hk he he1 hK in
theorem reduced_pointwise (s : Finset A) (t : ℝ) (ht : 0 ≤ t)
    (O : Block (Spin (TorusSite d L))) (k : TorusSite d L) :
    fullQ k (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t O) ≤
      ∑ l, propExp (reducedMatrix P (perturbWeight P K)) t k l * fullQ l O :=
  flow_propagate _ (familyGen_gkls J h β κ ε P K s hk he hK) _
    (reducedMatrix_nonneg P _ (perturbWeight_nonneg P K))
    (familyGen_defect J h β κ ε P K s he he1 hK) t ht O k

include hk he he1 hK in
theorem family_pointwise (s : Finset A) (t : ℝ) (ht : 0 ≤ t)
    (O : Block (Spin (TorusSite d L))) (k : TorusSite d L) :
    fullQ k (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t O) ≤
      ∑ l, propExp (propMatrix κ P (perturbWeight P K)) t k l * fullQ l O :=
  (reduced_pointwise J h β κ ε P K hk he he1 hK s t ht O k).trans
    (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (reducedExp_le κ P _ hk (perturbWeight_nonneg P K) t ht k l) (fullQ_nonneg l O))

variable (hL : 3 ≤ L) (H : ℝ) (hH : 0 ≤ H) (hb : WeightBound P (perturbWeight P K) H)

include hk he he1 hK hL hH hb in
theorem reduced_propagation_bound (s : Finset A) :
    PropagationBounds (familyGen J h β κ ε P K s)
      (reducedMatrix P (perturbWeight P K)) (reducedRate d H) :=
  assemble_propagation _ _ _ (reducedMatrix_nonneg P _ (perturbWeight_nonneg P K))
    (reducedRate_nonneg d H hH) (reducedMatrix_column hL P _ H hb)
    (reduced_pointwise J h β κ ε P K hk he he1 hK s)

include hk he he1 hK hL hH hb in
theorem common_propagation_bound (s : Finset A) :
    PropagationBounds (familyGen J h β κ ε P K s)
      (propMatrix κ P (perturbWeight P K)) (propRate d κ H) :=
  assemble_propagation _ _ _ (propMatrix_nonneg κ P _ hk (perturbWeight_nonneg P K))
    (propRate_nonneg d κ H hk hH) (propMatrix_column hL κ P _ H hk (perturbWeight_nonneg P K) hb)
    (family_pointwise J h β κ ε P K hk he he1 hK s)

end
end IsingStability.Stopped
