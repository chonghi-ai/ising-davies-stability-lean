import EntropyDissipation
import EntropyPinsker

/-! # Sharp TV consequence of the frozen log-Sobolev input -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem frozenTV_pinsker (x : Spin ↥I) (t : ℝ) (ht : 0 ≤ t) :
    frozenTV J h β I τ t x ^ 2 ≤ frozenEntropy J h β I τ x t / 2 := by
  let p := frozenGibbs J h β I τ
  let f := frozenDensity J h β I τ x t
  have hn (y) : 0 ≤ p y := frozenGibbs_nonneg J h β I τ y
  have hf (y) : 0 ≤ f y :=
    div_nonneg (frozenKernel_mem J h β I τ t ht x y).1 (hn y)
  have he : frozenTV J h β I τ t x = (∑ y, p y * |f y - 1|) / 2 := by
    unfold frozenTV
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← abs_of_nonneg (hn y),← abs_mul,mul_sub,mul_one]
    change _ = |frozenGibbs J h β I τ y * frozenDensity J h β I τ x t y - _|
    rw [frozenDensity_mul]
  have hh : (∑ y, p y * |f y - 1|)^2 / 2 ≤ frozenEntropy J h β I τ x t :=
    entropy_pinsker p f hf (frozenGibbs_sum J h β I τ) hn (frozenDensity_mass J h β I τ x t ht)
  rw [he]
  linarith only [hh]

theorem frozenEntropy_start (x : Spin ↥I)
    (hmin : rateFloor d J h β ^ I.card ≤ frozenGibbs J h β I τ x) :
    Real.log (1 / frozenGibbs J h β I τ x) ≤
      (I.card : ℝ) * Real.log (1 / rateFloor d J h β) := by
  have hf := rateFloor_pos d J h β
  rw [← Real.log_pow,div_pow,one_pow]
  exact Real.log_le_log (one_div_pos.mpr (frozenGibbs_pos _ _ _ _ _ _))
    (one_div_le_one_div_of_le (pow_pos hf _) hmin)

theorem frozenTV_of_LSI (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (γ : ℝ)
    (hg : 0 < γ) (hls : FrozenLSI J h β I τ γ) (x : Spin ↥I)
    (hmin : rateFloor d J h β ^ I.card ≤ frozenGibbs J h β I τ x)
    (t : ℝ) (ht : 0 ≤ t) :
    frozenTV J h β I τ t x ≤ Real.sqrt ((I.card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
      Real.exp (-(rateFloor d J h β * γ) * t) := by
  let a := rateFloor d J h β * γ
  have ha : 0 < a := mul_pos (rateFloor_pos _ _ _ _) hg
  have hsq : frozenTV J h β I τ t x ^ 2 ≤
      (I.card : ℝ) * Real.log (1 / rateFloor d J h β) / 2 * (Real.exp (-a * t))^2 := by
    have hu := (frozenEntropy_decay J h β I τ hl hJ hb γ hls x t ht).trans
      (mul_le_mul_of_nonneg_right (frozenEntropy_start J h β I τ x hmin) (Real.exp_pos _).le)
    rw [show -(2 * (rateFloor d J h β * γ)) * t = (-a*t)+(-a*t) by unfold a; ring,
      Real.exp_add] at hu
    linarith only [hu,frozenTV_pinsker J h β I τ x t ht]
  have hv := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le] at hv
  exact hv

end
end IsingStability.Stopped
