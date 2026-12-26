import StoppedDerivative
import TaggedFTC
import TaggedMaps

/-!
# The stopped Duhamel identity and its finite block specialization

X is the surviving space and Y the single-copy space. The sign of the
integral comes from taking the negative of the backward product as a
primitive. The conclusion includes convergence for arbitrary tags.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Analytic
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  (A : Y →L[ℝ] Y) (G : X →L[ℝ] X) (R F : X →L[ℝ] Y)
  (h : ∀ x, A (R x) = R (G x) + F x) {T : ℝ}

include h in
theorem stopped_hasIntegral (hT : 0 ≤ T) (x : X) :
    HasTaggedIntegral T (fun s => evolveAt A (T-s) (F (evolveAt G s x)))
      (evolveAt A T (R x) - R (evolveAt G T x)) := by
  have hd (s : ℝ) : HasDerivAt (fun u => -evolveAt A (T-u) (R (evolveAt G u x)))
      (evolveAt A (T-s) (F (evolveAt G s x))) s := by
    exact (stopped_derivative A G R F h T x s).neg.congr_deriv (neg_neg _)
  have ht := tagged_ftc hT hd (exit_continuous A G F T x)
  rw [sub_self, sub_zero, evolveAt_zero, evolveAt_zero, neg_sub_neg] at ht
  exact ht

include h in
theorem stopped_duhamel (hT : 0 ≤ T) (x : X) :
    evolveAt A T (R x) = R (evolveAt G T x) +
      taggedIntegral T (fun s => evolveAt A (T-s) (F (evolveAt G s x))) := by
  rw [(stopped_hasIntegral A G R F h hT x).integral_eq hT]
  abel

theorem no_flux_intertwines (hn : ∀ x, A (R x) = R (G x)) (hT : 0 ≤ T) (x : X) :
    evolveAt A T (R x) = R (evolveAt G T x) := by
  have h0 : ∀ v, A (R v) = R (G v) + (0 : X →L[ℝ] Y) v := by simp [hn]
  rw [stopped_duhamel A G R 0 h0 hT]
  have hz (u : ℝ) : evolveAt A (T-u) ((0 : X →L[ℝ] Y) (evolveAt G u x)) = 0 := by
    simp [evolveAt]
  simp only [hz, taggedIntegral_zero_fun hT, add_zero]

end Analytic

section Matrices
variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W]

/-- Integration of a block family uses joint norm convergence in the
finite array of all its complex entries. -/
def blockIntegral (T : ℝ) (f : ℝ → I → Block W) : I → Block W :=
  decodeB (taggedIntegral T (fun s => encodeB (f s)))

def HasBlockIntegral (T : ℝ) (f : ℝ → I → Block W) (z : I → Block W) : Prop :=
  HasTaggedIntegral T (fun s => encodeB (f s)) (encodeB z)

theorem HasBlockIntegral.integral_eq {T : ℝ} {f : ℝ → I → Block W} {z : I → Block W}
    (hz : HasBlockIntegral T f z) (hT : 0 ≤ T) : blockIntegral T f = z :=
  congrArg decodeB (HasTaggedIntegral.integral_eq hz hT)

theorem HasBlockIntegral.entry_eq {T : ℝ} {f : ℝ → I → Block W} {z : I → Block W}
    (hz : HasBlockIntegral T f z) (hT : 0 ≤ T) (i : I) (a b : W) :
    taggedIntegral T (fun s => f s i a b) = z i a b :=
  HasTaggedIntegral.entry_eq hz hT i a b

theorem HasBlockIntegral.pos {T : ℝ} {f : ℝ → I → Block W} {z : I → Block W}
    (hz : HasBlockIntegral T f z) (hT : 0 ≤ T)
    (hf : ∀ s ∈ Set.Icc 0 T, ∀ i, psd (f s i)) (i : I) : psd (z i) :=
  HasTaggedIntegral.block_psd hz hT hf i

theorem blockIntegral_zero_time (f : ℝ → I → Block W) : blockIntegral 0 f = 0 := by
  rw [blockIntegral, taggedIntegral_zero_time]
  rfl

variable (A : (J → Block W) →ₗ[ℝ] (J → Block W)) (G : (I → Block W) →ₗ[ℝ] (I → Block W))
    (R F : (I → Block W) →ₗ[ℝ] (J → Block W)) (h : ∀ x, A (R x) = R (G x) + F x)

include h in
theorem block_stopped_hasIntegral {T : ℝ} (hT : 0 ≤ T) (y : I → Block W) :
    HasBlockIntegral T (fun s => blockFlow A (T-s) (F (blockFlow G s y)))
      (blockFlow A T (R y) - R (blockFlow G T y)) := by
  have hc (v : BVec I W) : blockCLM A (blockCLM R v) =
      blockCLM R (blockCLM G v) + blockCLM F v := by
    change encodeB (A (R (decodeB v))) = encodeB (R (G (decodeB v)) + F (decodeB v))
    rw [h]
  exact stopped_hasIntegral (blockCLM A) (blockCLM G) (blockCLM R) (blockCLM F) hc hT (encodeB y)

include h in
theorem block_stopped {T : ℝ} (hT : 0 ≤ T) (y : I → Block W) :
    blockFlow A T (R y) = R (blockFlow G T y) +
      blockIntegral T (fun s => blockFlow A (T-s) (F (blockFlow G s y))) := by
  rw [(block_stopped_hasIntegral A G R F h hT y).integral_eq hT]
  abel

end Matrices
end
end IsingStability.Stopped
