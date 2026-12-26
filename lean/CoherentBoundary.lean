import CoherentSectors
import FullPinch

/-! # The stationary boundary qubit in Proposition 7.2(c)

The labels τ and υ are full-lattice extensions of boundary configurations.
Only their coordinates in A minus activeSites A affect the formula.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (A : Finset (TorusSite d L)) (τ υ : Spin (TorusSite d L))

def boundaryExchange (z : Spin ↥A) : Spin ↥A :=
  fun i => if i.val ∈ activeSites A ∨ τ i.val = υ i.val then z i else !(z i)

theorem boundaryExchange_inv : Function.Involutive (boundaryExchange A τ υ) := by
  intro z
  funext i
  unfold boundaryExchange
  split <;> simp

def boundarySwap : Spin ↥A ≃ Spin ↥A where
  toFun := boundaryExchange A τ υ
  invFun := boundaryExchange A τ υ
  left_inv := boundaryExchange_inv A τ υ
  right_inv := boundaryExchange_inv A τ υ

theorem boundarySwap_join (x : Spin ↥(activeSites A)) :
    boundarySwap A τ υ (regionJoin A τ x) = regionJoin A υ x := by
  funext i
  change boundaryExchange A τ υ _ _ = _
  by_cases hi : i.val ∈ activeSites A
  · simp [boundaryExchange,hi,regionJoin,supportPatch_pos _ _ _ _ hi]
  · rw [boundaryExchange,regionJoin_boundary A τ x i hi,regionJoin_boundary A υ x i hi]
    cases hu : τ i.val <;> cases hv : υ i.val <;> simp [hi]

theorem boundaryPair_ne (hne : ∃ k ∈ A \ activeSites A, τ k ≠ υ k)
    (x y : Spin ↥(activeSites A)) :
    regionJoin A τ x ≠ regionJoin A υ y := by
  obtain ⟨k,hk,hn⟩ := hne
  obtain ⟨ha,hi⟩ := Finset.mem_sdiff.mp hk
  intro he
  have hx := congrFun he ⟨k,ha⟩
  rw [regionJoin_boundary _ _ _ _ hi,regionJoin_boundary _ _ _ _ hi] at hx
  exact hn hx

def coherentBoundary : Block (Spin ↥A) :=
  let p := frozenGibbs J h β (activeSites A) τ
  pairedDiagonal p (regionJoin A τ) (regionJoin A υ) + pairedOff p (regionJoin A τ) (regionJoin A υ)

theorem coherentBoundary_sum :
    coherentBoundary J h β A τ υ =
      ∑ x, (frozenGibbs J h β (activeSites A) τ x / 2) •
       (Matrix.single (regionJoin A τ x) (regionJoin A τ x) 1 +
        Matrix.single (regionJoin A υ x) (regionJoin A υ x) 1 +
        (Matrix.single (regionJoin A τ x) (regionJoin A υ x) 1 +
        Matrix.single (regionJoin A υ x) (regionJoin A τ x) 1)) :=
  paired_expansion _ _ _

variable (hl : 3 ≤ L) (hf : frozenField (activeSites A) τ = frozenField (activeSites A) υ)
    (hne : ∃ k ∈ A \ activeSites A, τ k ≠ υ k)

include hne in
theorem coherentBoundary_pinch :
    spinPinch Finset.univ (coherentBoundary J h β A τ υ) =
    pairedDiagonal (frozenGibbs J h β (activeSites A) τ) (regionJoin A τ) (regionJoin A υ) := by
  rw [fullPinch_eq_diag]
  exact paired_pinch _ _ _ (fun x => boundaryPair_ne A τ υ hne x x)

include hne in
theorem coherentBoundary_norm :
    IsState (coherentBoundary J h β A τ υ) ∧
    traceNorm (coherentBoundary J h β A τ υ -
      spinPinch Finset.univ (coherentBoundary J h β A τ υ)) = 1 := by
  have hp := paired_signs (frozenGibbs J h β (activeSites A) τ)
    (regionJoin A τ) (regionJoin A υ) (boundarySwap A τ υ) (boundaryExchange_inv A τ υ)
    (boundarySwap_join A τ υ) (frozenGibbs_nonneg _ _ _ _ _) (frozenGibbs_sum _ _ _ _ _)
    (fun x => boundaryPair_ne A τ υ hne x x)
  refine ⟨hp.1,?_⟩
  rw [coherentBoundary_pinch J h β A τ υ hne,coherentBoundary,add_sub_cancel_left]
  exact hp.2.2.2

include hl hf in
theorem coherentBoundary_components :
    let D := pairedDiagonal (frozenGibbs J h β (activeSites A) τ) (regionJoin A τ) (regionJoin A υ)
    let O := pairedOff (frozenGibbs J h β (activeSites A) τ) (regionJoin A τ) (regionJoin A υ)
    regionSubsystem J h β 0 A D = 0 ∧ regionSubsystem J h β 0 A O = 0 := by
  have h₁ := pairedGibbs_stationary J h β A τ τ rfl hl
  have h₂ := pairedGibbs_stationary J h β A υ υ rfl hl
  have h₃ := pairedGibbs_stationary J h β A τ υ hf hl
  have h₄ := pairedGibbs_stationary J h β A υ τ hf.symm hl
  unfold pairedGibbs at h₁ h₂ h₃ h₄
  rw [← frozenGibbs_of_field J h β _ τ υ hf hl] at h₂ h₄
  simp only [pairedDiagonal,pairedOff,map_smul,map_add,h₁,h₂,h₃,h₄,add_zero,smul_zero,and_self]

include hl hf hne in
theorem coherentBoundary_stationary :
    StationaryState (regionSubsystem J h β 0 A) (coherentBoundary J h β A τ υ) := by
  refine (stationary_iff_generator _ _).mpr ⟨(coherentBoundary_norm J h β A τ υ hne).1,?_⟩
  obtain ⟨hd,ho⟩ := coherentBoundary_components J h β A τ υ hl hf
  rw [coherentBoundary,map_add,hd,ho,add_zero]

include hl hf hne in
theorem coherentBoundary_exact (t : ℝ) :
    let D := regionSubsystem J h β 0 A
    let ρ := coherentBoundary J h β A τ υ
    StationaryState D ρ ∧ EntryFlow.flow D t ρ = ρ ∧
    traceNorm (EntryFlow.flow D t (ρ - spinPinch Finset.univ ρ)) = 1 := by
  intro D ρ
  have hs := coherentBoundary_stationary J h β A τ υ hl hf hne
  refine ⟨hs,fixed_of_generator_zero D ρ ((stationary_iff_generator D ρ).mp hs).2 t,?_⟩
  have hpin : D (spinPinch Finset.univ ρ) = 0 := by
    rw [show ρ = coherentBoundary J h β A τ υ from rfl,coherentBoundary_pinch J h β A τ υ hne]
    exact (coherentBoundary_components J h β A τ υ hl hf).1
  have hsub : D (ρ - spinPinch Finset.univ ρ) = 0 := by
    rw [map_sub,((stationary_iff_generator D ρ).mp hs).2,hpin,sub_zero]
  rw [fixed_of_generator_zero _ _ hsub]
  exact (coherentBoundary_norm J h β A τ υ hne).2

end
end IsingStability.Stopped

