import Wing30Transfer
import Ent30Terminal

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} {J : ℝ}

def relative (J h : ℝ) (x : Spin (TorusSite d L)) :=
  graphEnergy torusNbr J h x - graphEnergy torusNbr 0 h x

theorem relative_flip (hl : 3 ≤ L) (hJ : 0 ≤ J) (h : ℝ) (i : TorusSite d L)
    (x : Spin (TorusSite d L)) :
    |relative J h (fullFlip i x) - relative J h x| ≤ 4*d*J := by
  have he := graphField_abs torusNbr 0 hJ i x
  rw [torusNbr_card hl, abs_zero,add_zero] at he
  push_cast at he
  have hu : relative J h (fullFlip i x) - relative J h x =
      torusLoss 0 h i x - torusLoss J h i x := by
    rw [torusLoss_eq_energy_diff hl,torusLoss_eq_energy_diff hl]
    unfold relative
    ring
  rw [hu]
  unfold torusLoss isingLoss graphField
  simp only [graphField,add_zero] at he
  rw [abs_le] at he ⊢
  split <;> constructor <;> linarith only [he]

theorem oscillation (hl : 3 ≤ L) (hJ : 0 ≤ J) (h : ℝ) (I : Finset (TorusSite d L))
    (τ : Spin (TorusSite d L)) (x y : Spin ↥I) :
    (frozenEnergy J h I τ x - frozenEnergy 0 h I τ x) -
      (frozenEnergy J h I τ y - frozenEnergy 0 h I τ y) ≤ I.card * (4*d*J) := by
  let u := (4:ℝ)*d*J
  have hp := Ent.path I τ (relative J h) (fun _ => u^2) (fun _ => sq_nonneg _)
    (fun v _ i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (relative_flip hl hJ h i v) 2)
    I Finset.Subset.rfl (fill I τ x) (fill I τ y) (fill_out _ _ _)
    (fun i hi => (fill_out _ _ _ _ hi).trans (fill_out _ _ _ _ hi).symm)
  rw [Finset.sum_const,nsmul_eq_mul] at hp
  apply le_of_sq_le_sq _ (by positivity)
  exact hp.trans_eq (by dsimp [u];ring)

end
end IsingStability.Stopped.Wing
