import BallGeneratorLocal
import BallGeneratorRelabel

/-!
# The unrestricted time bound from the ball of full size

At full size there are no spectator sites. The subsystem has a basis
canonically equivalent to the original spin basis, so its unextended
error profile transfers exactly to the whole torus.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Univ
variable (V : Type) [Fintype V]

def fullRegionSpins : Spin ↥(Finset.univ : Finset V) ≃ Spin V where
  toFun u x := u ⟨x, Finset.mem_univ x⟩
  invFun σ i := σ i.val
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq V]

theorem supportPatch_univ (σ : Spin V) (u : Spin ↥(Finset.univ : Finset V)) :
    supportPatch (fun x : V => x ∈ Finset.univ) σ u = fullRegionSpins V u := by
  funext x
  exact supportPatch_pos _ _ _ x (Finset.mem_univ x)

theorem onSupport_univ (D : EndBlock (Spin ↥(Finset.univ : Finset V))) :
    onSupport (fun x : V => x ∈ Finset.univ) D = relabelOp (fullRegionSpins V) D := by
  ext M σ τ
  rw [onSupport_patch, relabelOp_eval, relabelBlock_apply]
  simp only [supportPatch_univ]
  rfl

end Univ

variable (d L : ℕ) (J h β κ : ℝ)

theorem regionSubsystem_univ :
    relabelOp (fullRegionSpins (TorusSite d L))
      (regionSubsystem J h β κ (Finset.univ : Finset (TorusSite d L))) =
      referenceGen d L J h β κ := by
  rw [← onSupport_univ, ← ballRestriction_eq_onSupport, ballRestriction_univ]

theorem limitTimeBound_univ (TimeBound : (ℝ → ℝ) → Prop)
    (hu : LimitTimeBound (regionSubsystem J h β κ (Finset.univ : Finset (TorusSite d L)))
      TimeBound) :
    LimitTimeBound (referenceGen d L J h β κ) TimeBound :=
  limitTimeBound_relabel _ _ _ (regionSubsystem_univ d L J h β κ) TimeBound hu

end
end IsingStability.Stopped
