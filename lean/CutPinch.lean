import PinchTrace
import SinglePositive
import SingleFlipBound

/-!
# Full dephasing covariance of the cut generator

The update permutation preserves equality of the two ball labels.
The exterior perturbation acts separately on each two-sided block.
Thus pinching commutes with the generator on the whole matrix algebra,
including the kernel of pinching.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section General
variable {U W : Type} [DecidableEq U]

theorem ampGen_blockPinch (K : EndBlock W) (M : Block (U × W)) :
    ampGen U K (blockPinch M) = blockPinch (ampGen U K M) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [blockPinch_apply]
  change K (ampBlock i j (blockPinch M)) a b = if i = j then K (ampBlock i j M) a b else 0
  by_cases h : i = j
  · rw [ite_eq_left h]
    have he : ampBlock i j (blockPinch M) = ampBlock i j M := by
      ext u v
      simp [ampBlock_apply, blockPinch_apply, h]
    rw [he]
  · rw [ite_eq_right h]
    have he : ampBlock i j (blockPinch M) = 0 := by
      ext u v
      simp [ampBlock_apply, blockPinch_apply, h]
    rw [he, map_zero]
    rfl

theorem siteOp_blockPinch [Fintype U] [Fintype W] (f : U × W ≃ U × W)
    (hf : ∀ i j, (f i).1 = (f j).1 ↔ i.1 = j.1)
    (spin : U × W → Bool) (ω : U × W → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (M : Block (U × W)) :
    siteOp f spin ω r κ (blockPinch M) = blockPinch (siteOp f spin ω r κ M) := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [siteOp_apply, blockPinch_apply, h, (hf i j).mpr h]
  · simp [siteOp_apply, blockPinch_apply, h, mt (hf i j).mp h]

end General

variable {C S E : Type} [DecidableEq C] [DecidableEq S] [DecidableEq E]

theorem physicalFlip_label_iff (k : Vertex C S E) (i j : Basis3 C S E) :
    (physicalFlip k i).1 = (physicalFlip k j).1 ↔ i.1 = j.1 := by
  cases k with
  | inl l => exact (flipAt l).injective.eq_iff
  | inr e => rfl

variable [Fintype C] [Fintype S] [Fintype E]
    (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

theorem physicalSite_pinch (i : Vertex C S E) (M : Block (Basis3 C S E)) :
    physicalSite g J h β κ i (blockPinch M) = blockPinch (physicalSite g J h β κ i M) :=
  siteOp_blockPinch _ (physicalFlip_label_iff i) _ _ _ _ M

theorem cutGen_pinch (M : Block (Basis3 C S E)) :
    cutGen g J h β κ K (blockPinch M) = blockPinch (cutGen g J h β κ K M) := by
  rw [cutGen, coreTensor_onExterior]
  simp only [LinearMap.add_apply, sum_at, map_add, map_sum, physicalSite_pinch, ampGen_blockPinch]

theorem cutFlow_pinch (t : ℝ) (M : Block (Basis3 C S E)) :
    EntryFlow.flow (cutGen g J h β κ K) t (pinchBall M) =
      pinchBall (EntryFlow.flow (cutGen g J h β κ K) t M) :=
  flow_blockPinch _ (cutGen_pinch g J h β κ K) t M

theorem cutDual_pinch (hk : 0 ≤ κ) (hK : IsGKLS K) (t : ℝ) (A : Block (Basis3 C S E)) :
    flowDual (cutGen g J h β κ K) t (pinchBall A) =
      pinchBall (flowDual (cutGen g J h β κ K) t A) :=
  flowDual_blockPinch _ (cutGen_pinch g J h β κ K) (cutGen_gkls g J h β κ K hk hK) t A

end
end IsingStability.Stopped
