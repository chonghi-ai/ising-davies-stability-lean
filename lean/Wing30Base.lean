import Wing30Step
import Ent30Terminal
import Geo30

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} {J h β : ℝ}

def base (p : ℝ) (n : ℕ) := max 1 (n:ℝ) * (p^n)⁻¹

theorem terminal (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (n : ℕ) (hn : I.card ≤ n) :
    Geo.P (Test J h β) I (base (rateFloor d J h β) n) := by
  intro H W ht
  obtain ⟨τ,F,rfl,rfl⟩ := ht
  have hp := pow_pos (rateFloor_pos d J h β) n
  have hu := Ent.terminal_card (pin J h β I τ) I τ F (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _)
    hp (terminal_atom _ _ _ _ τ hl hJ hb hn)
  refine hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_trans (show (I.card:ℝ) ≤ n by exact_mod_cast hn) (le_max_right 1 _))
      (inv_pos.mpr hp).le) ?_)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (pin_nn _ _ _ _ _ _) (sq_nonneg _)

theorem base_pos {p : ℝ} (hp : 0 < p) (n : ℕ) : 0 < base p n := by
  unfold base
  positivity

open Susc.Free.SL
theorem scale (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J) :
    ∃ a : ℕ, 0 < a ∧ ∀ L, 3 ≤ L → ∀ i j : TorusSite d L, ∀ n : ℕ,
      n*a ≤ torusDepth i j → Susc.corr J β i j ≤ (1/2)^n := by
  obtain ⟨r,_,_,hr⟩ := (geometric hJ hb he (by norm_num : (0:ℝ) < 1/2)).exists
  exact ⟨d*(r+1)+1,by omega,hr⟩

end
end IsingStability.Stopped.Wing
