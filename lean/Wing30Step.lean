import Wing30Test
import Cov30Frozen

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L a : ℕ} {J h β : ℝ}
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)

theorem compare (h : ℝ) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    Compare d L J h β := DSS.frozen_bound h hl hJ hb

theorem exponential {I X Y : Finset (TorusSite d L)} (hx : X ⊆ I) (hy : Y ⊆ I)
    {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Real.exp (X.card * (Y.card * ((1/2)^n / (4*p^2)))) ≤
      Real.exp ((I.card:ℝ)^2/(4*p^2)*(1/2)^n) := by
  have h1 : (X.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hx
  have h2 : (Y.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hy
  apply Real.exp_le_exp.mpr
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

include hl hJ hb
theorem step (h : ℝ) (hc : ∀ i j : TorusSite d L, ∀ n : ℕ,
    n*a ≤ torusDepth i j → Susc.corr J β i j ≤ (1/2)^n) :
    Geo.Step (rateFloor d J h β) a (Test (d := d) (L := L) J h β) := by
  intro I X Y hx hy hd n hn ε he he' hex c _ hX hY A W ht
  obtain ⟨τ,F,rfl,rfl⟩ := ht
  have hr := ratio hl hJ hb (compare h hl hJ hb) τ hx hy hd
    (fun i hi j hj => hc i j n (hn i hi j hj))
    ((sub_le_sub (exponential hx hy (rateFloor_pos d J h β) n) le_rfl).trans hex)
  apply (Ent.quasi (pin J h β I τ) (view X) (view Y) (fun x => F x ^ 2)
    (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _) (fun _ => sq_nonneg _) he he' hr).trans
  rw [mul_assoc,mul_add c]
  exact mul_le_mul_of_nonneg_left (add_le_add (child J h β hx τ F hX) (child J h β hy τ F hY))
    (div_nonneg (by linarith) (by linarith))

end
end IsingStability.Stopped.Wing
