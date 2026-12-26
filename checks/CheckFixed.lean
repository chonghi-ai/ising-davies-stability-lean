import Fixed34
open IsingStability.Stopped
set_option autoImplicit false
#print IsingStability.Stopped.Sectors34.Pieces
#print IsingStability.Stopped.Sectors34.represent
#print IsingStability.Stopped.Sectors34.algebra
#print IsingStability.Stopped.Sectors34.iso
#print IsingStability.Stopped.Fixed34.label
#print IsingStability.Stopped.Fixed34.directSum
#print IsingStability.Stopped.Fixed34.Matches
#check IsingStability.Stopped.Ball34.charge_eq
#check IsingStability.Stopped.Ball34.charge_multiplicity
#check IsingStability.Stopped.Ball34.oppositeWord_charge
#check IsingStability.Stopped.Ball34.balanced_count
#check IsingStability.Stopped.Ball34.twice
#check IsingStability.Stopped.Ball34.depth_one
#check IsingStability.Stopped.Ball34.exterior
#check IsingStability.Stopped.Ball34.centre
#check IsingStability.Stopped.Ball34.rim_eq
#check IsingStability.Stopped.Ball34.rim_card
#check IsingStability.Stopped.Ball34.const_inj
#check IsingStability.Stopped.Ball34.field
#check IsingStability.Stopped.Ball34.layer
#check IsingStability.Stopped.Ball34.pairs_dimension
#check IsingStability.Stopped.Ball34.diagonal
#check IsingStability.Stopped.Ball34.multiplicities
#check IsingStability.Stopped.Ball34.pairs
#check IsingStability.Stopped.Sectors34.assemble_injective
#check IsingStability.Stopped.Sectors34.assemble_off
#check IsingStability.Stopped.Sectors34.assemble_on
#check IsingStability.Stopped.Sectors34.amplify_apply
#check IsingStability.Stopped.Sectors34.amplify_injective
#check IsingStability.Stopped.Sectors34.represent_apply
#check IsingStability.Stopped.Sectors34.dimension
#check IsingStability.Stopped.Sectors34.squares
#check IsingStability.Stopped.Fixed34.extend_at
#check IsingStability.Stopped.Fixed34.outer_join
#check IsingStability.Stopped.Fixed34.inside_join
#check IsingStability.Stopped.Fixed34.join_self
#check IsingStability.Stopped.Fixed34.label_eq
#check IsingStability.Stopped.Fixed34.write_join
#check IsingStability.Stopped.Fixed34.test_entries
#check IsingStability.Stopped.Fixed34.rep_entries
#check IsingStability.Stopped.Fixed34.average_rep
#check IsingStability.Stopped.Fixed34.test_is_rep
#check IsingStability.Stopped.Fixed34.test_rep
#check IsingStability.Stopped.Fixed34.mem_iff_test
#check IsingStability.Stopped.Fixed34.field_matches
#check IsingStability.Stopped.Fixed34.spin_matches
#check IsingStability.Stopped.Fixed34.xi_dual
#check IsingStability.Stopped.Fixed34.kernel_iff
#check IsingStability.Stopped.Fixed34.generator_iff_flow
#check IsingStability.Stopped.Fixed34.fixed_iff
#check IsingStability.Stopped.Fixed34.fixed_iff_flow
#check IsingStability.Stopped.Fixed34.diagonal_iff
#check IsingStability.Stopped.Fixed34.diagonal_iff_flow
#check IsingStability.Stopped.Fixed34.empty_interior
#check IsingStability.Stopped.Fixed34.dim
#check IsingStability.Stopped.Fixed34.dim_squares
#check IsingStability.Stopped.Fixed34.dim_diagonal
#check IsingStability.Stopped.Fixed34.ball
#check IsingStability.Stopped.Fixed34.plane
#check IsingStability.Stopped.Fixed34.all_active
#check IsingStability.Stopped.Fixed34.triangle

open scoped Classical Matrix.Norms.L2Operator
open Fixed34
variable {d L : ℕ} (A : Finset (TorusSite d L))
  (B C : Sectors34.Pieces (label A)) (J h β κ : ℝ) (O : Block (Spin ↥A))

example : (directSum A) (B * C) = (directSum A) B * (directSum A) C := map_mul _ _ _

example : (directSum A) (star B) = star ((directSum A) B) := map_star _ _

example (c : ℂ) : (directSum A) (c • B) = c • (directSum A) B := map_smul _ _ _

example (y : ↥(fixed A)) : ∃ b, (directSum A) b = y := (directSum A).surjective y

example : (directSum A).symm ((directSum A) B) = B := (directSum A).symm_apply_apply B

example (τ : Outer A) (x : Inner A) : (coordinates A) (Fixed34.join A τ x) = (τ,x) :=
  (coordinates A).apply_symm_apply (τ,x)

example (hl : 3 ≤ L) : O ∈ fixed A ↔ observableDual (regionXi J h β A (fieldLabel A)) O = O := by
  rw [xi_dual]
  exact mem_iff_test A J h β _ _ hl (field_matches A) O

example (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) :
    O ∈ fixed A ↔ observableDual (regionSubsystem J h β 0 A) O = 0 :=
  fixed_iff A J h β hl hJ hb O

example (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) :
    O ∈ fixed A ↔ ∀ t : ℝ, 0 ≤ t → flowDual (regionSubsystem J h β 0 A) t O = O :=
  fixed_iff_flow A J h β hl hJ hb O

example (hl : 3 ≤ L) (hk : 0 < κ) :
    O ∈ Fixed34.diagonal A ↔ ∀ t : ℝ, 0 ≤ t → flowDual (regionSubsystem J h β κ A) t O = O :=
  diagonal_iff_flow A J h β κ hl hk O

example (hl : 3 ≤ L) (ha : activeSites A = ∅) : O ∈ fixed A := empty_interior A hl ha O

example : Module.finrank ℂ ↥(fixed A) = ∑ w, (Fintype.card (Sectors34.Fiber (label A) w))^2 :=
  dim_squares A

example : Module.finrank ℂ ↥(Fixed34.diagonal A) = Fintype.card (Outer A) :=
  dim_diagonal A

example (o : TorusSite d L) (hs : Ball34.properSize d L) :
    Module.finrank ℂ ↥(fixed (geoBall o 1)) = Nat.choose (4*d) (2*d) := Fixed34.ball o hs

example (x : TorusSite 2 L) (hl : 3 ≤ L) :
    Module.finrank ℂ ↥(fixed (geoBall x 1)) = 70 ∧
    Module.finrank ℂ ↥(Fixed34.diagonal (geoBall x 1)) = 16 := plane x hl

example (x : TorusSite 2 L) (hl : 3 ≤ L) :
    Module.finrank ℂ ↥(Fixed34.diagonal (geoBall x 1)) <
    Module.finrank ℂ ↥(fixed (geoBall x 1)) := by
  rw [(plane x hl).1,(plane x hl).2]
  decide

example (x : TorusSite 3 5) : Module.finrank ℂ ↥(fixed (geoBall x 1)) = 924 :=
  (Fixed34.ball x ⟨by decide,by decide,.inl (by decide)⟩).trans (by decide)

example (x : TorusSite 1 3) : Module.finrank ℂ ↥(fixed (geoBall x 1)) = 1 :=
  (triangle x).1
