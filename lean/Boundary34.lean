import RegionFormula
import Sectors34

/-! Boundary coordinates and the image of the adjoint limiting projection. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Fixed34
noncomputable section
open scoped Matrix.Norms.L2Operator Classical
open Sectors34
variable {d L : ℕ} (A : Finset (TorusSite d L))

abbrev Inner := Spin ↥(activeSites A)
abbrev Outer := Spin ↥(A \ activeSites A)

def extend (τ : Outer A) : Spin (TorusSite d L) :=
  supportPatch (fun i => i ∈ A \ activeSites A) (fun _ => false) τ

theorem extend_at (τ : Outer A) (i : ↥(A \ activeSites A)) :
    extend A τ i.val = τ i := supportPatch_pos _ _ _ i.val i.property

def outer (σ : Spin ↥A) : Outer A := fun i => σ ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩

def join (τ : Outer A) (x : Inner A) := regionJoin A (extend A τ) x

theorem outer_join (τ : Outer A) (x : Inner A) : outer A (join A τ x) = τ := by
  funext i
  exact (regionJoin_boundary A _ _ _ (Finset.mem_sdiff.mp i.property).2).trans (extend_at A τ i)

theorem inside_join (τ : Outer A) (x : Inner A) : regionInside A (join A τ x) = x :=
  regionInside_join A _ _

theorem join_self (σ : Spin ↥A) : join A (outer A σ) (regionInside A σ) = σ := by
  funext i
  by_cases hi : i.val ∈ activeSites A
  · exact regionJoin_active A _ _ ⟨i.val,hi⟩
  exact (regionJoin_boundary A _ _ i hi).trans
    (extend_at A (outer A σ) ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩)

def coordinates : Spin ↥A ≃ Outer A × Inner A where
  toFun σ := (outer A σ,regionInside A σ)
  invFun q := join A q.1 q.2
  left_inv := join_self A
  right_inv q := Prod.ext (outer_join A q.1 q.2) (inside_join A q.1 q.2)

def field (τ : Outer A) := frozenField (activeSites A) (extend A τ)
def label : Outer A → Set.range (field A) := Set.rangeFactorization (field A)

theorem label_eq (τ υ : Outer A) : label A τ = label A υ ↔ field A τ = field A υ :=
  Subtype.ext_iff

theorem write_join (τ : Outer A) (x y : Inner A) :
    regionWrite A (join A τ x) y = join A τ y := regionWrite_join A _ x y

variable (J h β : ℝ) {W U : Type} [Fintype W] [DecidableEq W]
  (g : Outer A → W) (p : Spin ↥A → U)

def Matches : Prop := ∀ τ υ x z,
  p (join A τ x) = p (join A υ z) ↔ x = z ∧ g τ = g υ

def average (O : Block (Spin ↥A)) (τ υ : Outer A) :=
  ∑ y, frozenGibbs J h β (activeSites A) (extend A τ) y • O (join A τ y) (join A υ y)

def components (O : Block (Spin ↥A)) : Pieces g :=
  fun _ => Matrix.of fun i j => average A J h β O i.val j.val

omit [Fintype W] in
theorem test_entries (hl : 3 ≤ L) (hp : Matches A g p) (O : Block (Spin ↥A))
    (τ υ : Outer A) (x z : Inner A) :
    sectorTest J h β A p O (join A τ x) (join A υ z) =
      if x = z ∧ g τ = g υ then average A J h β O τ υ else 0 := by
  have hf : frozenField (activeSites A) (regionExtend A (join A τ x)) =
      frozenField (activeSites A) (extend A τ) := regionField_join A _ _
  rw [sectorTest_apply,frozenGibbs_of_field J h β _ _ _ hf hl]
  simp only [hp τ υ x z,write_join,average]

theorem rep_entries (B : Pieces g) (τ υ : Outer A) (x z : Inner A) :
    represent g (coordinates A) B (join A τ x) (join A υ z) =
      if x = z then assemble g B τ υ else 0 := by
  rw [represent_apply,show coordinates A (join A τ x) = (τ,x) from
    (coordinates A).apply_symm_apply (τ,x),show coordinates A (join A υ z) = (υ,z) from
    (coordinates A).apply_symm_apply (υ,z)]

theorem average_rep (B : Pieces g) (τ υ : Outer A) :
    average A J h β (represent g (coordinates A) B) τ υ = assemble g B τ υ := by
  simp only [average,rep_entries,ite_true,← Finset.sum_smul,frozenGibbs_sum,one_smul]

theorem test_is_rep (hl : 3 ≤ L) (hp : Matches A g p) (O : Block (Spin ↥A)) :
    sectorTest J h β A p O = represent g (coordinates A) (components A J h β g O) := by
  ext a b
  obtain ⟨⟨τ,x⟩,rfl⟩ := (coordinates A).symm.surjective a
  obtain ⟨⟨υ,z⟩,rfl⟩ := (coordinates A).symm.surjective b
  change sectorTest J h β A p O (join A τ x) (join A υ z) =
    represent g (coordinates A) _ (join A τ x) (join A υ z)
  rw [test_entries A J h β g p hl hp,rep_entries]
  by_cases hx : x = z
  · rw [ite_eq_left hx]
    by_cases he : g τ = g υ
    · rw [ite_eq_left ⟨hx,he⟩,assemble_on g _ he]; rfl
    · rw [ite_eq_right (fun h' => he h'.2),assemble_off g _ he]
  · rw [ite_eq_right hx,ite_eq_right (fun h' => hx h'.1)]

theorem test_rep (hl : 3 ≤ L) (hp : Matches A g p) (B : Pieces g) :
    sectorTest J h β A p (represent g (coordinates A) B) = represent g (coordinates A) B := by
  ext a b
  obtain ⟨⟨τ,x⟩,rfl⟩ := (coordinates A).symm.surjective a
  obtain ⟨⟨υ,z⟩,rfl⟩ := (coordinates A).symm.surjective b
  change sectorTest J h β A p _ (join A τ x) (join A υ z) =
    represent g (coordinates A) _ (join A τ x) (join A υ z)
  rw [test_entries A J h β g p hl hp,rep_entries,average_rep]
  by_cases hx : x = z
  · rw [ite_eq_left hx]
    by_cases he : g τ = g υ
    · rw [ite_eq_left ⟨hx,he⟩]
    · rw [ite_eq_right (fun h' => he h'.2),assemble_off g _ he]
  · rw [ite_eq_right hx,ite_eq_right (fun h' => hx h'.1)]

theorem mem_iff_test (hl : 3 ≤ L) (hp : Matches A g p) (O : Block (Spin ↥A)) :
    O ∈ algebra g (coordinates A) ↔ sectorTest J h β A p O = O := by
  constructor
  · rintro ⟨B,rfl⟩
    exact test_rep A J h β g p hl hp B
  · exact fun he => ⟨components A J h β g O,(test_is_rep A J h β g p hl hp O).symm.trans he⟩

end
end IsingStability.Stopped.Fixed34
