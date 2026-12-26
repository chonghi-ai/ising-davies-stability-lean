import PinningLSI
import LatticeRows

/-! # A uniform log-Sobolev constant from the full torus -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

def bdGamma (b χ : ℝ) : ℝ := (1/2 + b * Real.exp (2*b*χ))⁻¹

/-- External implication from Bauerschmidt and Dagallier, equation (1.7).
Only the final-temperature zero-field row bound enters. -/
def BDInput : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] [Nonempty U] (M : Matrix U U ℝ),
    BDAdmissible M → ∀ b : ℝ, 0 < b → ∀ χ : ℝ,
    (∀ i, bdRow (bdLaw M b 0) i ≤ χ) →
    ∀ f : U → ℝ, LawLSI (bdLaw M b f) (bdGamma b χ)

def subcriticalGamma (d : ℕ) (J β : ℝ) (C : (Fin d → ℤ) → ℝ) :=
  bdGamma ((1+4*d*J)*β) (∑' z, C z)

theorem subcriticalGamma_pos (d : ℕ) (J β : ℝ) (C : (Fin d → ℤ) → ℝ)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) : 0 < subcriticalGamma d J β C := by
  unfold subcriticalGamma bdGamma
  positivity

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem subcritical_LSI (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (C : (Fin d → ℤ) → ℝ) (habf : ABFSummable C)
    (hlps : LPSInput d J β C) (hbd : BDInput) :
    FrozenLSI J h β I τ (subcriticalGamma d J β C) := by
  let _ : Nonempty ↥(bdAll d L) := ⟨⟨fun _ => ⟨0,by omega⟩, Finset.mem_univ _⟩⟩
  have hs : 0 < 1+4*d*J := by positivity
  apply bdPin_transfer J h β I τ hJ
  intro n
  refine hbd _ (bdMatrix_admissible J (bdAll d L) hl hJ) _ (mul_pos hs hb) _ ?_
    (bdPinField h β I τ n)
  intro i
  rw [bdLaw_zero_field J _ hJ, mul_div_cancel_left₀ _ hs.ne']
  exact bdRow_le_lattice J β C habf hlps hl i

end
end IsingStability.Stopped

