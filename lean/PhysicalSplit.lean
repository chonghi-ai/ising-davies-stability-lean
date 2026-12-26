import GraphDavies
import SiteGKLS
import ExteriorGKLS
import ZInvariant

/-!
# Single-copy generator and the simultaneous use of Lemmas 4.3 and 4.4

K is the retained exterior perturbation in the Schrödinger picture.
It can be any finite GKLS generator. The common term acts on a whole
matrix algebra before taking the diagonal shared-label blocks.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev EndBlock (A : Type) := Block A →ₗ[ℝ] Block A

/-- The family may be indexed by all perturbation supports disjoint from B.
Each map already acts on the exterior, with spectator sites included. -/
def retained {P W : Type} [Fintype P] (ε : ℝ) (K : P → EndBlock W) : EndBlock W :=
  ε • ∑ a, K a

theorem retained_gkls {P W : Type} [Fintype P] [Fintype W] {ε : ℝ} {K : P → EndBlock W}
    (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) : IsGKLS (retained ε K) :=
  .scale he (.sum _ _ (fun a _ => hK a))

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

/-- The non-interior sum on the full algebra, including the perturbation. -/
def fullCommon : EndBlock (Basis3 C S E) :=
  (∑ o : Outer g, physicalSite g J h β κ (away C o.val)) + coreTensor (onExterior K)

/-- The same terms computed on the shared and exterior registers. -/
def commonOp : EndBlock (Label S E) :=
  (∑ o, outerSite g J h β κ o) + onExterior K

/-- The locally cut generator still has a Davies term at every vertex. -/
def cutGen : EndBlock (Basis3 C S E) :=
  (∑ i, physicalSite g J h β κ i) + coreTensor (onExterior K)

def commonD := restrictedGen (commonOp g J h β κ K)
def singleL := restrictedGen (cutGen g J h β κ K)

theorem fullCommon_eq :
    fullCommon g J h β κ K = coreTensor (commonOp g J h β κ K) := by
  simp only [fullCommon, commonOp, physical_outer, coreTensor_add, coreTensor_sum]

theorem cut_decomp : cutGen g J h β κ K =
    coreTensor (commonOp g J h β κ K) +
      ∑ i : Inner g, physicalSite g J h β κ (.inl i.val) := by
  rw [cutGen, shell_sum g, ← fullCommon_eq, fullCommon]
  abel

omit [DecidableEq C] [Fintype C] in
theorem common_z (l : S) (M : Block (Label S E)) :
    commonOp g J h β κ K (zConj l M) = zConj l (commonOp g J h β κ K M) := by
  simp only [commonOp, LinearMap.add_apply, sum_at, map_add, map_sum, exterior_z]
  congr 1
  exact Finset.sum_congr rfl fun o _ =>
    siteOp_z _ _ _ _ _ l (flip_shared_agree o.val l) M

omit [DecidableEq C] [Fintype C] in
theorem common_invariant (y : Spin S → Block (Spin E)) :
    commonOp g J h β κ K (packBlocks y) = packBlocks (commonD g J h β κ K y) :=
  zInvariant_pack _ (common_z g J h β κ K) y

omit [DecidableEq C] [Fintype C] in
theorem common_gkls (hk : 0 ≤ κ) (hK : IsGKLS K) : IsGKLS (commonOp g J h β κ K) := by
  apply IsGKLS.add _ (exterior_gkls S hK)
  apply IsGKLS.sum
  intro o _
  exact siteOp_gkls _ _ _ _ _ (flipAt_involutive o.val)
    (fun x => bit_write o.val x (!(bit o.val x))) (fun w => (isingRate_pos β w).le) hk

omit [DecidableEq C] [Fintype C] in
theorem common_trace (hk : 0 ≤ κ) (hK : IsGKLS K) (z : Spin S → Block (Spin E)) :
    ∑ s, matrixTrace (Spin E) (commonD g J h β κ K z s) = 0 := by
  rw [commonD, restrictedGen_apply, read_trace]
  exact (common_gkls g J h β κ K hk hK).trace _

theorem common_on_ball (y : Label C S → Block (Spin E)) :
    fullCommon g J h β κ K (packBlocks y) =
      packBlocks (liftCore (Spin C) (commonD g J h β κ K) y) := by
  rw [fullCommon_eq]
  exact coreTensor_pack _ (common_invariant g J h β κ K) _

/-- No input hypothesis about a one-copy generator is used in this column identity. -/
theorem cut_column (x : Label C S) (v : Block (Spin E)) :
    cutGen g J h β κ K (packBlocks (atom x v)) =
      packBlocks (liftCore (Spin C) (commonD g J h β κ K) (atom x v) +
        ∑ i : Inner g, (weigh (pBall g J h β i x) (fun a => atom (writeSpin i.val x a) v)
          - atom x v)) := by
  rw [cut_decomp, ← fullCommon_eq, LinearMap.add_apply, common_on_ball, sum_at]
  simp only [map_add, map_sum, map_sub, interior_updates_graph]

theorem physical_split :
    InteriorSplit (fun i : Inner g => i.val) (pBall g J h β) (commonD g J h β κ K)
      (singleL g J h β κ K) := by
  intro x v
  rw [singleL, restrictedGen_apply, cut_column, read_pack]

theorem cut_invariant (y : Label C S → Block (Spin E)) :
    cutGen g J h β κ K (packBlocks y) = packBlocks (singleL g J h β κ K y) := by
  rw [← sum_atom y]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cut_column, physical_split g J h β κ K i (y i)]

/-- The physical application of Lemma 4.4. Here L, D and p are all
constructed. The statement does not assume a splitting or a flow. -/
theorem physical_marginals (hk : 0 ≤ κ) (hK : IsGKLS K)
    (y : Good (Spin C) (Spin S) → Block (Spin E)) :
    let L := singleL g J h β κ K
    let D := commonD g J h β κ K
    let put := fun i : Inner g => writeSpin i.val
    let Q := jointGen (pBall g J h β) put D
    let out := exitMap (pBall g J h β) put D
    L (goodLeft (Spin C) (Spin S) (Block (Spin E)) y) = push Prod.fst (Q y) ∧
    L (goodRight (Spin C) (Spin S) (Block (Spin E)) y) = push Prod.snd (Q y) ∧
    (∑ x, matrixTrace (Spin E) (Q y x)) = 0 ∧
    ((∀ u, psd (y u)) → ∀ e, psd (out y e)) :=
  coupled_marginal_identities _ _ _ _ (pBall_mem g J h β)
    (physical_split g J h β κ K) (common_trace g J h β κ K hk hK) y

end
end IsingStability.Stopped
