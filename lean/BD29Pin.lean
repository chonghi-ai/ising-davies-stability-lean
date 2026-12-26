import BD29Rows
import EntropyTV
import BDPoint

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} {J h β X t : ℝ}

/-- Row parameter X is the zero-field supremum at the physical temperature. -/
def rowGamma (d : ℕ) (J β X : ℝ) := bdGamma ((1+4*d*J)*β) X

theorem rowGamma_pos (d : ℕ) (hJ : 0 ≤ J) (hb : 0 ≤ β) (X : ℝ) : 0 < rowGamma d J β X := by
  unfold rowGamma bdGamma
  positivity

/-- One application of the uniform-field theorem controls every pinning field,
without a row estimate on the restricted graph or at any other temperature. -/
theorem row_pin_LSI (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (n : ℕ) :
    LawLSI (bdPinLaw J h β I τ n) (rowGamma d J β X) := by
  let _ : Nonempty ↥(bdAll d L) := ⟨⟨fun _ => ⟨0,by omega⟩, Finset.mem_univ _⟩⟩
  have hs : 0 < 1+4*d*J := by positivity
  exact bd _ (bdMatrix_admissible J (bdAll d L) hl hJ) _ (mul_pos hs hb) _
    ((bdLaw_row_iff J β hJ X).mpr hu) (bdPinField h β I τ n)

theorem row_frozen_LSI (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) :
    FrozenLSI J h β I τ (rowGamma d J β X) :=
  bdPin_transfer J h β I τ hJ _ (row_pin_LSI hl hJ hb hu bd I τ)

theorem row_entropy (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (x : Spin ↥I) (ht : 0 ≤ t) :
    frozenEntropy J h β I τ x t ≤ (I.card : ℝ) * Real.log (1 / rateFloor d J h β) *
      Real.exp (-(2 * (rateFloor d J h β * rowGamma d J β X))*t) :=
  (frozenEntropy_decay J h β I τ hl hJ hb.le _ (row_frozen_LSI hl hJ hb hu bd I τ) x t ht).trans
    (mul_le_mul_of_nonneg_right
      (frozenEntropy_start J h β I τ x (frozenGibbs_floor J h β I τ hl hJ hb.le x))
      (Real.exp_pos _).le)

theorem row_TV (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (hu : ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X) (bd : BDInput)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (x : Spin ↥I) (ht : 0 ≤ t) :
    frozenTV J h β I τ t x ≤ Real.sqrt ((I.card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
      Real.exp (-(rateFloor d J h β * rowGamma d J β X) * t) :=
  frozenTV_of_LSI J h β _ τ hl hJ hb.le _ (rowGamma_pos d hJ hb.le X)
    (row_frozen_LSI hl hJ hb hu bd I τ) x (frozenGibbs_floor J h β I τ hl hJ hb.le x) t ht

end
end IsingStability.Stopped
