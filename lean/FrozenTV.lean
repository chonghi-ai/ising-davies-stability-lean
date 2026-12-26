import FrozenGibbs
import BallGenerator

/-!
# Frozen heat-bath kernels and their worst-case total variation

Use the point-indicator definition of the transition kernel. A bounded
test attaining the row norm and averaging against the invariant law turn
a pairwise oscillation estimate into a total variation bound.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def frozenKernel (t : ℝ) (x y : Spin ↥I) : ℝ :=
  evolveAt (heatQ (frozenProb J h β I τ)) t (Pi.single y 1) x

def frozenTV (t : ℝ) (x : Spin ↥I) : ℝ :=
  (∑ y, |frozenKernel J h β I τ t x y - frozenGibbs J h β I τ y|) / 2

theorem frozenKernel_test (t : ℝ) (f : Spin ↥I → ℝ) (x : Spin ↥I) :
    evolveAt (heatQ (frozenProb J h β I τ)) t f x =
      ∑ y, frozenKernel J h β I τ t x y * f y := by
  have hf : f = ∑ y, f y • Pi.single y (1:ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  unfold frozenKernel evolveAt
  conv_lhs => rw [hf]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem frozenTV_attains (t : ℝ) (x : Spin ↥I) :
    ∃ f : Spin ↥I → ℝ, (∀ y, |f y| ≤ 1) ∧
      evolveAt (heatQ (frozenProb J h β I τ)) t f x - ∑ y, frozenGibbs J h β I τ y * f y =
        2 * frozenTV J h β I τ t x := by
  let g := fun y => frozenKernel J h β I τ t x y - frozenGibbs J h β I τ y
  refine ⟨fun y => if 0 ≤ g y then 1 else -1,fun y => ?_,?_⟩
  · dsimp only
    split <;> norm_num
  rw [frozenKernel_test, ← Finset.sum_sub_distrib, frozenTV,
    mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sub_mul]
  change g y * (if 0 ≤ g y then 1 else -1) = |g y|
  split
  · next h => rw [mul_one, abs_of_nonneg h]
  · next h => rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]

theorem frozenTV_le (hl : 3 ≤ L) (J h β : ℝ) (I : Finset (TorusSite d L))
    (τ : Spin (TorusSite d L)) (t C : ℝ)
    (hosc : ∀ f : Spin ↥I → ℝ, (∀ y, |f y| ≤ 1) → ∀ x y,
      evolveAt (heatQ (frozenProb J h β I τ)) t f x -
      evolveAt (heatQ (frozenProb J h β I τ)) t f y ≤ 2 * C)
    (x : Spin ↥I) : frozenTV J h β I τ t x ≤ C := by
  obtain ⟨f,hf,he⟩ := frozenTV_attains J h β I τ t x
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (hosc f hf x y) (frozenGibbs_nonneg J h β I τ y))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, frozenGibbs_sum, one_mul,
    frozenGibbs_stationary hl, he] at hs
  linarith only [hs]

variable (A : Finset (TorusSite d L))

def frozenWorst (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun τ : Spin (TorusSite d L) =>
    Finset.univ.sup' Finset.univ_nonempty (frozenTV J h β (activeSites A) τ t))

theorem frozenWorst_le (t C : ℝ)
    (hb : ∀ τ x, frozenTV J h β (activeSites A) τ t x ≤ C) : frozenWorst J h β A t ≤ C :=
  (Finset.sup'_le_iff _ _).mpr fun τ _ => (Finset.sup'_le_iff _ _).mpr fun x _ => hb τ x

theorem frozenTV_le_worst (t : ℝ) (x : Spin ↥(activeSites A)) :
    frozenTV J h β (activeSites A) τ t x ≤ frozenWorst J h β A t :=
  (Finset.le_sup' (frozenTV J h β (activeSites A) τ t) (Finset.mem_univ x)).trans
    (Finset.le_sup' (fun u : Spin (TorusSite d L) =>
      Finset.univ.sup' Finset.univ_nonempty (frozenTV J h β (activeSites A) u t)) (Finset.mem_univ τ))

end
end IsingStability.Stopped

