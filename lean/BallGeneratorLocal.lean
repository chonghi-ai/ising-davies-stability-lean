import BallGenerator

/-!
# An exact generator on the subsystem

Build the restriction on the spins of the region alone. A transverse
term needs only those spins because all its neighbours are present.
Tensoring the resulting map with the identity on the complement gives
the ambient restriction, including the off-diagonal spectator entries.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Lift
variable {V : Type} (P : V → Prop) [DecidablePred P]

def liftRegion : EndBlock (Spin {x // P x}) →ₗ[ℝ] EndBlock (Spin V) where
  toFun := onSupport P
  map_add' _ _ := by ext M σ τ; rfl
  map_smul' _ _ := by ext M σ τ; rfl

variable [Fintype V] [DecidableEq V]

theorem liftRegion_Z (A : Finset V) (i : ↥A) :
    liftRegion (fun x => x ∈ A) (dissipator (pauliZ (fun σ : Spin ↥A => σ i))) =
      dissipator (pauliZ (fun σ : Spin V => σ i.val)) := by
  ext M σ τ
  simp only [liftRegion, LinearMap.coe_mk, AddHom.coe_mk, onSupport_patch,
    dissipator_Z]
  simp only [Matrix.sub_apply, pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply, supportPatch_restrict]

end Lift

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

def activeIndex (i : ↥(activeSites A)) : ↥A :=
  ⟨i.val, (Finset.mem_filter.mp i.property).1⟩

def regionLoss (i : ↥(activeSites A)) (u : Spin ↥A) : ℝ :=
  torusLoss J h i.val (supportPatch (fun x => x ∈ A) (fun _ => false) u)

theorem regionLoss_restrict (i : ↥(activeSites A)) (σ : Spin (TorusSite d L)) :
    regionLoss J h A i (fun x => σ x.val) = torusLoss J h i.val σ := by
  apply torusLoss_local
  intro k hk
  exact supportPatch_pos (fun x => x ∈ A) _ _ k (((mem_activeSites A i.val).mp i.property) hk)

def activeGenerator (i : ↥(activeSites A)) : EndBlock (Spin ↥A) :=
  siteOp (fullFlip (activeIndex A i)) (fun σ => σ (activeIndex A i))
    (regionLoss J h A i) (isingRate β) 0

theorem activeGenerator_gkls (i : ↥(activeSites A)) :
    IsGKLS (activeGenerator J h β A i) := by
  apply siteOp_gkls _ _ _ _ _ (fullFlip_involutive _) _ (fun w => (isingRate_pos β w).le) le_rfl
  intro σ
  exact Function.update_self _ _ _

theorem liftRegion_active (i : ↥(activeSites A)) :
    liftRegion (fun x => x ∈ A) (activeGenerator J h β A i) = torusSiteGen J h β 0 i.val := by
  ext M σ τ
  have hi : i.val ∈ A := (activeIndex A i).property
  simp only [liftRegion, LinearMap.coe_mk, AddHom.coe_mk, onSupport_patch,
    torusSiteGen, activeGenerator, activeIndex, siteOp_apply, Matrix.of_apply,
    fullFlip_inside_restrict (fun x => x ∈ A) i.val hi, regionLoss_restrict,
    supportPatch_inside_flip (fun x => x ∈ A) i.val hi, supportPatch_restrict]

def regionSubsystem : EndBlock (Spin ↥A) :=
  (∑ i : ↥(activeSites A), activeGenerator J h β A i) +
    κ • ∑ i : ↥A, dissipator (pauliZ (fun σ : Spin ↥A => σ i))

theorem regionSubsystem_gkls (hk : 0 ≤ κ) :
    IsGKLS (regionSubsystem J h β κ A) :=
  .add (.sum _ _ fun i _ => activeGenerator_gkls J h β A i)
    (.scale hk (.sum _ _ fun _ _ => .jump _))

theorem ballRestriction_eq_onSupport :
    ballRestriction J h β κ A = onSupport (fun x => x ∈ A) (regionSubsystem J h β κ A) := by
  change _ = liftRegion (fun x => x ∈ A) _
  rw [regionSubsystem, map_add, map_smul, map_sum, map_sum]
  rw [ballRestriction,
    ← Finset.sum_coe_sort (activeSites A) (torusSiteGen J h β 0),
    ← Finset.sum_coe_sort A (fun i => dissipator (pauliZ (fun σ : Spin (TorusSite d L) => σ i)))]
  refine congrArg₂ (· + ·) ?_ (congrArg (κ • ·) ?_)
  · exact Finset.sum_congr rfl fun i _ => (liftRegion_active J h β A i).symm
  · exact Finset.sum_congr rfl fun i _ => (liftRegion_Z A i).symm

end
end IsingStability.Stopped
