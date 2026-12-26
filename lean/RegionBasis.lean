import FrozenMarkov
import FrozenBoundary
import BallGeneratorLocal

/-! # Active coordinates with a frozen exterior -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (A : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
    (x : Spin ↥(activeSites A))

def regionJoin : Spin ↥A :=
  fun i => supportPatch (fun k => k ∈ activeSites A) τ x i.val

theorem regionJoin_active (i : ↥(activeSites A)) :
    regionJoin A τ x (activeIndex A i) = x i :=
  supportPatch_pos (fun k => k ∈ activeSites A) τ x i.val i.property

theorem regionJoin_boundary (i : ↥A) (hi : i.val ∉ activeSites A) :
    regionJoin A τ x i = τ i.val :=
  supportPatch_neg (fun k => k ∈ activeSites A) τ x i.val hi

theorem regionJoin_injective : Function.Injective (regionJoin A τ) := by
  intro x y he
  funext i
  simpa only [regionJoin_active] using congrFun he (activeIndex A i)

theorem regionJoin_flip (i : ↥(activeSites A)) :
    fullFlip (activeIndex A i) (regionJoin A τ x) = regionJoin A τ (fullFlip i x) := by
  funext j
  by_cases hj : j.val ∈ activeSites A
  · let k : ↥(activeSites A) := ⟨j.val,hj⟩
    change fullFlip (activeIndex A i) (regionJoin A τ x) (activeIndex A k) = _
    change _ = regionJoin A τ (fullFlip i x) (activeIndex A k)
    rw [regionJoin_active]
    by_cases he : k = i
    · rw [he]
      simp [fullFlip, regionJoin_active]
    · have hne : activeIndex A k ≠ activeIndex A i :=
        fun h' => he (Subtype.ext (congrArg (fun j : ↥A => j.val) h'))
      simp [fullFlip,hne,he,regionJoin_active]
  · have hne : j ≠ activeIndex A i :=
      by rintro rfl; exact hj i.property
    simp [fullFlip,hne,regionJoin_boundary A τ _ j hj]

theorem regionLoss_join (i : ↥(activeSites A)) :
    regionLoss J h A i (regionJoin A τ x) =
    torusLoss J h i.val (supportPatch (fun k => k ∈ activeSites A) τ x) :=
  regionLoss_restrict J h A i _

end
end IsingStability.Stopped

