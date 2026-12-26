import Boundary34
import RegionEmpty
import Ball34
import Block32Main

/-! Fixed observables in §7, including the example following Proposition 7.2. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Fixed34
noncomputable section
open scoped Matrix.Norms.L2Operator Classical
open Sectors34 Filter Topology
variable {d L : ℕ} (A : Finset (TorusSite d L)) (J h β κ : ℝ)

abbrev fixed := algebra (label A) (coordinates A)
abbrev diagonal := algebra (id : Outer A → Outer A) (coordinates A)

/-- A finite product presents the finite direct sum, indexed only by attained fields. -/
def directSum : Pieces (label A) ≃⋆ₐ[ℂ] ↥(fixed A) := iso _ _

theorem field_matches : Matches A (label A) (fieldLabel A) := by
  intro τ υ x z
  rw [label_eq]
  simp only [fieldLabel,join,regionInside_join,regionField_join,Prod.mk.injEq,field]

theorem spin_matches : Matches A (id : Outer A → Outer A) id := by
  intro τ υ x z
  change (coordinates A).symm (τ,x) = (coordinates A).symm (υ,z) ↔ x = z ∧ τ = υ
  rw [(coordinates A).symm.injective.eq_iff,Prod.mk.injEq,and_comm]

theorem xi_dual {U : Type} (p : Spin ↥A → U) (O : Block (Spin ↥A)) :
    observableDual (regionXi J h β A p) O = sectorTest J h β A p O := by
  ext i j
  rw [observableDual_apply,regionXi_trace,matrixTrace_single_mul]

theorem kernel_iff {W U : Type} [Fintype W] [DecidableEq W] {B c : ℝ}
    (g : Outer A → W) (p : Spin ↥A → U)
    (hl : 3 ≤ L) (hk : 0 ≤ κ) (hp : Matches A g p)
    (hm : RegionMixing J h β κ A p B c) (O : Block (Spin ↥A)) :
    O ∈ algebra g (coordinates A) ↔ observableDual (regionSubsystem J h β κ A) O = 0 := by
  have hv : ∀ M, Tendsto (fun t => EntryFlow.flow (regionSubsystem J h β κ A) t M)
      atTop (𝓝 (regionXi J h β A p M)) := hm.limit
  rw [mem_iff_test A J h β g p hl hp,← xi_dual]
  exact Cover.limit_exact hv (regionSubsystem_gkls J h β κ A hk) O

theorem generator_iff_flow {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U)
    (hd : IsGKLS D) (O : Block U) :
    observableDual D O = 0 ↔ ∀ t : ℝ, 0 ≤ t → flowDual D t O = O := by
  constructor
  · intro he t _
    rw [flowDual_eq_exp D hd,fixed_of_generator_zero _ _ he]
  · intro hf
    have hall (t : ℝ) : flowDual D t O = O := by
      rcases le_total 0 t with ht|ht
      · exact hf t ht
      have h' := flowDual_add D hd t (-t) O
      rw [add_neg_cancel,hf _ (neg_nonneg.mpr ht),hf 0 le_rfl] at h'
      exact h'.symm
    ext i j
    have h' := flowDual_deriv D hd O i j
    simp only [hall] at h'
    exact h'.unique (hasDerivAt_const (0:ℝ) _)

theorem fixed_iff (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (O : Block (Spin ↥A)) :
    O ∈ fixed A ↔ observableDual (regionSubsystem J h β 0 A) O = 0 :=
  kernel_iff A J h β 0 _ _ hl le_rfl (field_matches A) (proposition_72 J h β A hl hJ hb) O

theorem fixed_iff_flow (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (O : Block (Spin ↥A)) :
    O ∈ fixed A ↔ ∀ t : ℝ, 0 ≤ t → flowDual (regionSubsystem J h β 0 A) t O = O :=
  (fixed_iff A J h β hl hJ hb O).trans
    (generator_iff_flow _ (regionSubsystem_gkls J h β 0 A le_rfl) O)

theorem diagonal_iff (hl : 3 ≤ L) (hk : 0 < κ) (O : Block (Spin ↥A)) :
    O ∈ diagonal A ↔ observableDual (regionSubsystem J h β κ A) O = 0 :=
  kernel_iff A J h β κ _ _ hl hk.le (spin_matches A) (proposition_71 J h β κ A hl hk) O

theorem diagonal_iff_flow (hl : 3 ≤ L) (hk : 0 < κ) (O : Block (Spin ↥A)) :
    O ∈ diagonal A ↔ ∀ t : ℝ, 0 ≤ t → flowDual (regionSubsystem J h β κ A) t O = O :=
  (diagonal_iff A J h β κ hl hk O).trans
    (generator_iff_flow _ (regionSubsystem_gkls J h β κ A hk.le) O)

theorem empty_interior (hl : 3 ≤ L) (ha : activeSites A = ∅) (O : Block (Spin ↥A)) :
    O ∈ fixed A := by
  rw [fixed_iff A 1 0 0 hl one_pos le_rfl,empty_regionSubsystem _ _ _ _ ha]
  ext i j
  simp [observableDual_apply]

theorem dim : Module.finrank ℂ ↥(fixed A) =
    Fintype.card {q : Outer A × Outer A // field A q.1 = field A q.2} :=
  (dimension (label A) (coordinates A)).trans (Fintype.card_congr
    (Equiv.subtypeEquivRight (fun q => label_eq A q.1 q.2)))

theorem dim_squares : Module.finrank ℂ ↥(fixed A) =
    ∑ w, (Fintype.card (Fiber (label A) w))^2 := squares _ _

theorem dim_diagonal : Module.finrank ℂ ↥(diagonal A) = Fintype.card (Outer A) := by
  rw [diagonal,dimension]
  exact Fintype.card_congr {
    toFun := fun q => q.val.1
    invFun := fun τ => ⟨(τ,τ),rfl⟩
    left_inv := fun q => Subtype.ext (Prod.ext rfl q.property)
    right_inv := fun _ => rfl }

theorem ball (o : TorusSite d L) (hs : Ball34.properSize d L) :
    Module.finrank ℂ ↥(fixed (geoBall o 1)) = Nat.choose (4*d) (2*d) :=
  (dim _).trans (Ball34.pairs_dimension o (extend _) (extend_at _) hs)

theorem plane (x : TorusSite 2 L) (hl : 3 ≤ L) :
    Module.finrank ℂ ↥(fixed (geoBall x 1)) = 70 ∧
    Module.finrank ℂ ↥(diagonal (geoBall x 1)) = 16 :=
  ⟨(dim _).trans (Ball34.pairs x hl (extend _) (extend_at _)),
    (dim_diagonal _).trans (Ball34.diagonal x hl)⟩

theorem all_active (ha : activeSites A = A) :
    Module.finrank ℂ ↥(fixed A) = 1 ∧ Module.finrank ℂ ↥(diagonal A) = 1 := by
  have ho : Subsingleton (Outer A) := by
    unfold Outer
    rw [ha,Finset.sdiff_self]
    infer_instance
  let u : Unique (Outer A) := uniqueOfSubsingleton (fun _ => false)
  rw [dim,dim_diagonal]
  let v : Unique {q : Outer A × Outer A // field A q.1 = field A q.2} :=
    uniqueOfSubsingleton ⟨(default,default),rfl⟩
  exact ⟨Fintype.card_unique,Fintype.card_unique⟩

theorem triangle (x : TorusSite 1 3) :
    Module.finrank ℂ ↥(fixed (geoBall x 1)) = 1 ∧
    Module.finrank ℂ ↥(diagonal (geoBall x 1)) = 1 := by
  apply all_active
  rw [geoBall_all_of_diameter x (by decide : 1 * (3/2) ≤ 1),activeSites_univ]

end
end IsingStability.Stopped.Fixed34
