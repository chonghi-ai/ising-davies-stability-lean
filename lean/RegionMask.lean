import RegionBasis

/-! # Masks and boundary coordinates -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical

def pairMask {U : Type} (p : U → U → Prop) : EndBlock U where
  toFun O := Matrix.of fun i j => if p i j then O i j else 0
  map_add' X Y := by ext i j; by_cases h : p i j <;> simp [h]
  map_smul' r X := by ext i j; by_cases h : p i j <;> simp [h]

theorem pairMask_apply {U : Type} (p : U → U → Prop) (O : Block U) (i j : U) :
    pairMask p O i j = if p i j then O i j else 0 := rfl

variable {d L : ℕ} (A : Finset (TorusSite d L)) (σ : Spin ↥A)

def regionInside : Spin ↥(activeSites A) := fun i => σ (activeIndex A i)
def regionExtend : Spin (TorusSite d L) := supportPatch (fun k => k ∈ A) (fun _ => false) σ
def regionField := frozenField (activeSites A) (regionExtend A σ)

theorem regionExtend_mem (k : ↥A) : regionExtend A σ k.val = σ k :=
  supportPatch_pos (fun k => k ∈ A) _ σ k.val k.property

theorem regionJoin_self : regionJoin A (regionExtend A σ) (regionInside A σ) = σ := by
  funext j
  by_cases hj : j.val ∈ activeSites A
  · exact regionJoin_active A _ _ ⟨j.val,hj⟩
  rw [regionJoin_boundary A _ _ _ hj, regionExtend_mem]

theorem regionInside_join (τ : Spin (TorusSite d L)) (x : Spin ↥(activeSites A)) :
    regionInside A (regionJoin A τ x) = x := funext (regionJoin_active A τ x)

end
end IsingStability.Stopped

