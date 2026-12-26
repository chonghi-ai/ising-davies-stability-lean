import CoherentCriterion
import FieldBall

/-! # A graph ball supports the explicit stationary qubit exactly in these cases -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L R : ℕ} (J h β : ℝ) (o : TorusSite d L)

/-- This concerns the displayed two-boundary family, not arbitrary stationary states. -/
theorem coherentBoundary_ball_iff (hJ : 0 < J) (hd : 0 < d) (hR : 1 ≤ R) (hl : 2*R+3 ≤ L) :
    (∃ τ υ : Spin (TorusSite d L),
      (∃ y ∈ geoBall o R \ activeSites (geoBall o R), τ y ≠ υ y) ∧
      let D := regionSubsystem J h β 0 (geoBall o R)
      let ρ := coherentBoundary J h β (geoBall o R) τ υ
      StationaryState D ρ ∧ ∀ t : ℝ, EntryFlow.flow D t ρ = ρ ∧
        traceNorm (EntryFlow.flow D t (ρ - spinPinch Finset.univ ρ)) = 1) ↔
    R = 1 ∨ 2 ≤ d := by
  rw [← fieldBall_collision_iff o hd hR hl]
  have hL : 3 ≤ L := by omega
  constructor
  · rintro ⟨τ,υ,hne,hs,_⟩
    exact ⟨τ,υ,(coherentBoundary_stationary_iff J h β _ τ υ hL hJ hne).mp hs,hne⟩
  · rintro ⟨τ,υ,hf,hne⟩
    exact ⟨τ,υ,hne,coherentBoundary_stationary J h β _ τ υ hL hf hne,
      fun t => (coherentBoundary_exact J h β _ τ υ hL hf hne t).2⟩

end
end IsingStability.Stopped

