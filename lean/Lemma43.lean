import PhysicalSplit
import PositiveStep
import PositiveExp
import TraceDual

/-!
# Lemma 4.3. Interior updates and common evolution

The state generator H on the shared and exterior registers is constructed
from the finite graph. Its exponential is the actual real operator
exponential on complex entries. Invariance, positivity, and preservation of
the ordinary complex trace are conclusions, not hypotheses on this flow.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Dual
variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W] [DecidableEq C] [DecidableEq S]

theorem trace_core_sectors (M O : Block (Label C S × W)) :
    matrixTrace _ (M * O) = ∑ c, ∑ d, matrixTrace _ (coreSector c d M * coreSector d c O) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, Fintype.sum_prod_type, coreSector_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm (f := fun d s => ∑ i, ∑ t, ∑ j, M ((c,s),i) ((d,t),j) * O ((d,t),j) ((c,s),i))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]

theorem core_tensor_dual (H : EndBlock (Spin S × W)) (hg : IsGKLS H)
    (M O : Block (Label C S × W)) [DecidableEq W] :
    matrixTrace _ (coreTensor H M * O) = matrixTrace _ (M * coreTensor (observableDual H) O) := by
  rw [trace_core_sectors, trace_core_sectors]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  exact observableDual_trace H hg (coreSector c d M) (coreSector d c O)

end Dual

/-- Positivity for every finite GKLS state generator, with a fixed
quadratic correction followed by removal of the scalar shift. -/
theorem IsGKLS.flow_pos {A : Type} [Fintype A] {H : EndBlock A} (hg : IsGKLS H)
    (t : ℝ) (ht : 0 ≤ t) (M : Block A) (hm : psd M) : psd (EntryFlow.flow H t M) := by
  classical
  exact matrixFlow_pos H hg.positiveStep t ht M hm

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

def sharedFlow := restrictedFlow (EntryFlow.flow (commonOp g J h β κ K))

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_series (t : ℝ) (ht : 0 ≤ t) (y : Spin S → Block (Spin E))
    (u : Spin S) (i j : Spin E) :
    HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • ((commonD g J h β κ K ^ n) y u i j))
      (sharedFlow g J h β κ K t y u i j) :=
  restrictedFlow_hasSum _ _ (common_invariant g J h β κ K) (canonical_fullExp _) t ht y u i j

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_lift (t : ℝ) (ht : 0 ≤ t) (y : Spin S → Block (Spin E)) :
    EntryFlow.flow (commonOp g J h β κ K) t (packBlocks y) =
    packBlocks (sharedFlow g J h β κ K t y) :=
  restrictedFlow_pack _ _ (common_invariant g J h β κ K) (canonical_fullExp _) t ht y

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_zero (y : Spin S → Block (Spin E)) :
    sharedFlow g J h β κ K 0 y = y :=
  restrictedFlow_zero _ _ (canonical_fullExp _) y

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Spin S → Block (Spin E)) :
    sharedFlow g J h β κ K (s+t) y =
      sharedFlow g J h β κ K s (sharedFlow g J h β κ K t y) :=
  restrictedFlow_add_of_exp _ _ (common_invariant g J h β κ K) (canonical_fullExp _) s t hs ht y

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_deriv (y : Spin S → Block (Spin E)) (u : Spin S) (i j : Spin E) :
    HasDerivWithinAt (fun t => sharedFlow g J h β κ K t y u i j)
      (commonD g J h β κ K y u i j) (Set.Ici 0) 0 :=
  restrictedFlow_deriv_of_exp _ _ (canonical_fullExp _) y u i j

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_pos (hk : 0 ≤ κ) (hK : IsGKLS K)
    (t : ℝ) (ht : 0 ≤ t) (y : Spin S → Block (Spin E)) (hy : ∀ s, psd (y s)) (u : Spin S) :
    psd (sharedFlow g J h β κ K t y u) :=
  restrictedFlow_pos _ (common_gkls g J h β κ K hk hK).flow_pos t ht y hy u

omit [DecidableEq C] [Fintype C] in
theorem sharedFlow_trace (hk : 0 ≤ κ) (hK : IsGKLS K)
    (t : ℝ) (ht : 0 ≤ t) (y : Spin S → Block (Spin E)) :
    ∑ u, matrixTrace _ (sharedFlow g J h β κ K t y u) = ∑ u, matrixTrace _ (y u) :=
  restrictedFlow_trace _ (fullExp_trace _ _ (canonical_fullExp _)
    (common_gkls g J h β κ K hk hK).trace) t ht y

/-- Both parts of Lemma 4.3 in one statement. H is the state generator on
the shared register and exterior. Its observable dual acts as in the paper. -/
theorem interior_updates_and_common_evolution (hk : 0 ≤ κ) (hK : IsGKLS K) :
    let H := commonOp g J h β κ K
    let D := commonD g J h β κ K
    let F := sharedFlow g J h β κ K
    (∀ (i : Inner g) (x : Label C S) (v : Block (Spin E)),
      physicalSite g J h β κ (.inl i.val) (packBlocks (atom x v)) =
        packBlocks (weigh (pBall g J h β i x) (fun a => atom (writeSpin i.val x a) v) - atom x v)) ∧
    IsGKLS H ∧
    fullCommon g J h β κ K = coreTensor H ∧
    (∀ M O, matrixTrace _ (fullCommon g J h β κ K M * O) =
      matrixTrace _ (M * coreTensor (observableDual H) O)) ∧
    (∀ l O, observableDual H (zConj l O) = zConj l (observableDual H O)) ∧
    (∀ l M, H (zConj l M) = zConj l (H M)) ∧
    (∀ y, H (packBlocks y) = packBlocks (D y)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ y u i j,
      HasSum (fun n : ℕ => (t^n / n.factorial : ℝ) • ((D ^ n) y u i j)) (F t y u i j)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ y, (∀ s, psd (y s)) → ∀ u, psd (F t y u)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ y, ∑ u, matrixTrace _ (F t y u) = ∑ u, matrixTrace _ (y u)) ∧
    (∀ y, fullCommon g J h β κ K (packBlocks y) = packBlocks (liftCore (Spin C) D y)) := by
  have hg := common_gkls g J h β κ K hk hK
  refine ⟨interior_updates_graph g J h β κ, hg, fullCommon_eq g J h β κ K, ?_,
    observableDual_z _ hg (common_z g J h β κ K), common_z g J h β κ K,
    common_invariant g J h β κ K, sharedFlow_series g J h β κ K, sharedFlow_pos g J h β κ K hk hK,
    sharedFlow_trace g J h β κ K hk hK, common_on_ball g J h β κ K⟩
  intro M O
  rw [fullCommon_eq]
  exact core_tensor_dual _ hg M O

end
end IsingStability.Stopped
