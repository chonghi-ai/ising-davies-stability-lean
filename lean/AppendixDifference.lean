import BathAmplitude
import SignedSize

/-! # Appendix A.1 and equality for arbitrary finite ancillas -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {d L : ℕ} (J h β : ℝ) (i : TorusSite d L)
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)

def bathDifference (κ : ℝ) :=
  torusSiteGen J h β κ i - torusSiteGen J h 0 κ i

theorem bathDifference_signed (κ : ℝ) :
    bathDifference J h β i κ =
    siteOp (fullFlip i) (fun x => x i) (torusLoss J h i) (bathOffset β) 0 :=
  signedSite_sub _ _ _ _ _ _

theorem bathDifference_point (κ : ℝ) (x : Spin (TorusSite d L)) :
    bathDifference J h β i κ (pointInput x) =
      bathOffset β (torusLoss J h i x) • (pointInput (fullFlip i x) - pointInput x) := by
  rw [bathDifference_signed,signedSite_point _ _ _ _ (fullFlip_involutive i)]

include hl hJ hb

theorem bathDifference_max (κ : ℝ) :
    IsGreatest (traceBall (bathDifference J h β i κ)) (bathSize d J h β) ∧
    IsGreatest (diamondBall (bathDifference J h β i κ)) (bathSize d J h β) := by
  rw [bathDifference_signed]
  exact signedSite_norm _ _ _ _ (fullFlip_involutive i) (fun x => by simp [fullFlip])
    (bathAligned h) _ (bathSize_nonneg J h β hJ hb d)
    (bathOffset_le J h β i hl hJ hb) (bathOffset_aligned J h β i hl hJ hb)

theorem bathDifference_dual (κ : ℝ) :
    inducedNorm (observableDual (bathDifference J h β i κ)) = bathSize d J h β := by
  rw [bathDifference_signed]
  exact signedSite_dual_size _ _ _ _ (fullFlip_involutive i) (fun x => by simp [fullFlip])
    (bathAligned h) _ (bathSize_nonneg J h β hJ hb d)
    (bathOffset_le J h β i hl hJ hb) (bathOffset_aligned J h β i hl hJ hb)

theorem bathDifference_attained (κ : ℝ) :
    let ρ := pointInput (bathAligned (d:=d) (L:=L) h)
    IsState ρ ∧ traceNorm ρ = 1 ∧
    traceNorm (bathDifference J h β i κ ρ) = bathSize d J h β := by
  dsimp only
  rw [bathDifference_signed]
  exact ⟨pointInput_state _,pointInput_norm _,
    signedSite_attains _ _ _ _ (fullFlip_involutive i) (fun x => by simp [fullFlip])
      (bathAligned h) _ (bathSize_nonneg J h β hJ hb d)
      (bathOffset_le J h β i hl hJ hb) (bathOffset_aligned J h β i hl hJ hb)⟩

theorem appendix_A1 (κ : ℝ) :
    let D := torusSiteGen J h β κ i - torusSiteGen J h 0 κ i
    let b := Real.tanh (β * (2*(d:ℝ)*J + |h|))
    traceSize D = b ∧ diamondSize D = b ∧ inducedNorm (observableDual D) = b ∧
    ∃ ρ, IsState ρ ∧ traceNorm ρ = 1 ∧ traceNorm (D ρ) = b := by
  have hu := bathDifference_max J h β i hl hJ hb κ
  exact ⟨hu.1.csSup_eq,hu.2.csSup_eq,bathDifference_dual J h β i hl hJ hb κ,
    _,bathDifference_attained J h β i hl hJ hb κ⟩

end
end IsingStability.Stopped
