import BlockFlow
import TorusInstance
import Ancilla

/-!
# The one-copy flow after exit

The cut leaves all Davies terms in place. The surviving perturbation is a
single generator on the exterior, amplified by the whole ball register.
This identification is valid even between different ball configurations.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- The nested action on the core, shared labels and exterior coincides with
the amplification having the entire ball as its ancillary register. -/
theorem coreTensor_onExterior (C S : Type) {W : Type} (K : EndBlock W) :
    coreTensor (C := C) (onExterior (S := S) K) = ampGen (Label C S) K := by
  ext M i j
  rfl

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

theorem physicalSite_gkls (hk : 0 ≤ κ) (i : Vertex C S E) :
    IsGKLS (physicalSite g J h β κ i) := by
  unfold physicalSite
  apply siteOp_gkls _ _ _ _ _ (physicalFlip_involutive i) _ (fun w => (isingRate_pos β w).le) hk
  intro x
  rw [physicalFlip_chart, Function.update_self]

theorem cutGen_gkls (hk : 0 ≤ κ) (hK : IsGKLS K) :
    IsGKLS (cutGen g J h β κ K) := by
  rw [cutGen, coreTensor_onExterior]
  exact .add (IsGKLS.sum _ _ (fun i _ => physicalSite_gkls g J h β κ hk i))
    (hK.ampGen (Label C S))

theorem singleFlow_pos (hk : 0 ≤ κ) (hK : IsGKLS K) (t : ℝ) (ht : 0 ≤ t)
    (y : Label C S → Block (Spin E)) (hy : ∀ i, psd (y i)) (i : Label C S) :
    psd (blockFlow (singleL g J h β κ K) t y i) := by
  rw [singleL, blockFlow_eq_restrictedFlow _ (cut_invariant g J h β κ K) t ht y]
  exact restrictedFlow_pos _ (cutGen_gkls g J h β κ K hk hK).flow_pos t ht y hy i

theorem singleFlow_trace (hk : 0 ≤ κ) (hK : IsGKLS K) (t : ℝ) (ht : 0 ≤ t)
    (y : Label C S → Block (Spin E)) :
    (∑ i, matrixTrace _ (blockFlow (singleL g J h β κ K) t y i)) =
      ∑ i, matrixTrace _ (y i) := by
  rw [singleL, blockFlow_eq_restrictedFlow _ (cut_invariant g J h β κ K) t ht y]
  exact restrictedFlow_trace _ (fullExp_trace _ _ (canonical_fullExp _)
    (cutGen_gkls g J h β κ K hk hK).trace) t ht y

end
end IsingStability.Stopped
