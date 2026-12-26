import HeatEigen
import SolvableClocks

/-!
# Conventions in the periodic zero-field chain

The column operator is minus the forward generator on signed masses.
The sum has one term per site. There is no volume divisor.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

def mswFlip (K : ℝ) (i : TorusSite d L) (σ : Spin (TorusSite d L)) : ℝ :=
  1/2 - 1/2 * spinSign (σ i) * Real.tanh (K * ∑ j ∈ torusNbr i, spinSign (σ j))

theorem msw_rate (J β : ℝ) (i : TorusSite d L) (σ : Spin (TorusSite d L)) :
    mswFlip (β*J) i σ = isingRate β (torusLoss J 0 i σ) := by
  rw [mswFlip,torusLoss,isingRate_loss,isingProb_tanh,graphField,add_zero,← mul_assoc β]
  cases hi : σ i <;> norm_num [spinSign] <;> ring

def mswNegForward (d L : ℕ) (K : ℝ) : Module.End ℝ (Spin (TorusSite d L) → ℝ) where
  toFun w σ := ∑ i, (mswFlip K i σ * w σ -
    mswFlip K i (fullFlip i σ) * w (fullFlip i σ))
  map_add' u v := by
    funext σ
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' a w := by
    funext σ
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem msw_conjugate (hl : 3 ≤ L) (J β : ℝ) (f : Spin (TorusSite d L) → ℝ)
    (σ : Spin (TorusSite d L)) :
    mswNegForward d L (β*J) (fun x => gibbsProb J 0 β x * f x) σ =
      -gibbsProb J 0 β σ * heatQ (torusProb J 0 β) f σ := by
  rw [torus_heatQ_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [msw_rate,msw_rate,mul_left_comm _ (gibbsProb J 0 β (fullFlip i σ)),
    ← mul_assoc (gibbsProb J 0 β (fullFlip i σ)),← gibbs_balance hl]
  ring

end
end IsingStability.Stopped

