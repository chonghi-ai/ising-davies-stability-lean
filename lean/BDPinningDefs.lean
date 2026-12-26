import BDMatrixGibbs

/-! # Full-torus approximation by diverging fields -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
abbrev bdAll (d L : ℕ) := (Finset.univ : Finset (TorusSite d L))

def bdRestrict (x : Spin ↥(bdAll d L)) : Spin ↥I :=
  fun j => x ⟨j.val,Finset.mem_univ _⟩

def bdPinField (n : ℕ) : ↥(bdAll d L) → ℝ :=
  fun j => β*h + if j.val ∈ I then 0 else (n:ℝ)/2 * spinSign (τ j.val)

def bdPinLaw (n : ℕ) : Spin ↥(bdAll d L) → ℝ :=
  bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) (bdPinField h β I τ n)

def bdLift (y : Spin ↥I) : Spin ↥(bdAll d L) :=
  fun j => supportPatch (fun k => k ∈ I) τ y j.val

theorem bdRestrict_lift (y : Spin ↥I) : bdRestrict I (bdLift I τ y) = y :=
  funext fun i => supportPatch_pos (fun k => k ∈ I) τ y i.val i.property

end
end IsingStability.Stopped

