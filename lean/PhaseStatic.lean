import PhaseScale

/-!
# Static origin observable

The length argument is the radius r. The side length in the CDR and MO
statements is 2r+1. Spin reversal exchanges the two boundary conditions.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def cubeMean (d : ℕ) (J h β : ℝ) (r : ℕ) (a : Bool) : ℝ :=
  ∑ x, frozenGibbs J h β (phaseCube d r) (fun _ => a) x * spinSign (x (phaseOrigin d r))

def cubeSpread (d : ℕ) (J h β : ℝ) (r : ℕ) : ℝ :=
  cubeMean d J h β r true - cubeMean d J h β r false

variable (d : ℕ) (J h β : ℝ) (r : ℕ)

theorem cubeMean_swap (a : Bool) :
    cubeMean d J (-h) β r (!a) = -cubeMean d J h β r a := by
  unfold cubeMean
  rw [← (phaseSwap ↥(phaseCube d r)).sum_comp
    (fun x => frozenGibbs J (-h) β (phaseCube d r) (fun _ => !a) x * spinSign (x (phaseOrigin d r)))]
  have he : (fun _ : PhaseBox d r => !a) = phaseSwap _ (fun _ => a) := rfl
  simp only [he,frozenGibbs_swap,phaseSwap_sign,mul_neg,Finset.sum_neg_distrib]

theorem cubeSpread_swap : cubeSpread d J (-h) β r = cubeSpread d J h β r := by
  have hp : cubeMean d J (-h) β r true = -cubeMean d J h β r false :=
    cubeMean_swap d J h β r false
  have hm : cubeMean d J (-h) β r false = -cubeMean d J h β r true :=
    cubeMean_swap d J h β r true
  rw [cubeSpread,cubeSpread,hp,hm]
  ring

theorem cubeSpread_scale : cubeSpread d (β*J) (β*h) 1 r = cubeSpread d J h β r := by
  simp only [cubeSpread,cubeMean,frozenGibbs_scale]

theorem cubeSpread_abs_scale : cubeSpread d (β*J) |β*h| 1 r = cubeSpread d J h β r := by
  rcases le_total 0 (β*h) with h₁|h₁
  · rw [abs_of_nonneg h₁,cubeSpread_scale]
  · rw [abs_of_nonpos h₁,cubeSpread_swap,cubeSpread_scale]

end
end IsingStability.Stopped
