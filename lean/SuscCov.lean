import SuscGriffiths

/-! # The duplicate-spin covariance identity and ferromagnetic torus correlations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


variable {V : Type} [Fintype V] [DecidableEq V] {f g H : Spin V → ℝ}

theorem paired (h : Twin H) (hf : Sign f) (hg : Sign g) :
    0 ≤ ∑ x, ∑ y, (f x - f y) * (g x - g y) * Real.exp (H x) * Real.exp (H y) := by
  let D (x y) := (f x - f y) * (g x - g y) * Real.exp (H x) * Real.exp (H y)
  have hs (x : Spin V) : ∑ y, D x y = ∑ z, D x (turn z x) := by
    have eq (z : Spin V) : turn z x = turn x z := by
      funext i
      cases hx : x i <;> cases hz : z i <;> simp [turn,hx,hz]
    simp_rw [eq]
    exact (Equiv.sum_comp (turn x) (D x)).symm
  change 0 ≤ ∑ x, ∑ y, D x y
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun z _ => ?_
  have hc : 0 ≤ (1-f z)*(1-g z) := mul_nonneg
    (by rcases hf.1 z with hx|hx <;> norm_num [hx])
    (by rcases hg.1 z with hx|hx <;> norm_num [hx])
  have hu := h z _ positive_zero _ (hf.mul hg)
  refine (mul_nonneg hc hu).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [D,hf.2,hg.2,zero_add,Real.exp_add]
  ring

theorem griffiths (h : Twin H) (hf : Sign f) (hg : Sign g) :
    (∑ x, f x * Real.exp (H x)) * (∑ x, g x * Real.exp (H x)) ≤
    (∑ x, f x * g x * Real.exp (H x)) * (∑ x, Real.exp (H x)) := by
  have ha := paired h hf hg
  have eq (x y) : (f x - f y) * (g x - g y) * Real.exp (H x) * Real.exp (H y) =
      f x * g x * Real.exp (H x) * Real.exp (H y) + Real.exp (H x) * (f y * g y * Real.exp (H y)) -
      f x * Real.exp (H x) * (g y * Real.exp (H y)) -
      g x * Real.exp (H x) * (f y * Real.exp (H y)) := by ring
  simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul] at ha
  linarith

variable {d L : ℕ} {J β : ℝ}

theorem torus_twin (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    Twin (fun x : Spin (TorusSite d L) => -β * graphEnergy torusNbr J 0 x) := by
  let k (i j : TorusSite d L) (x : Spin (TorusSite d L)) :=
    β*J/2 * (spinSign (x i)*spinSign (x j))
  have hs := twin_sum Finset.univ (fun i x => ∑ j ∈ torusNbr i, k i j x)
    (fun i _ => twin_sum (torusNbr i) (k i) fun j _ =>
      twin_term ((sign_at i).mul (sign_at j)) (show 0 ≤ β*J/2 by positivity))
  refine Eq.mpr (congrArg Twin ?_) hs
  funext x
  simp only [torus_energy_formula,k,← Finset.mul_sum]
  ring

theorem corr_nonneg (hJ : 0 ≤ J) (hb : 0 ≤ β) (i j : TorusSite d L) :
    0 ≤ corr J β i j := by
  have hh : Twin (fun x : Spin (TorusSite d L) => (-β * graphEnergy torusNbr J 0 x)/2) := by
    refine Eq.mpr (congrArg Twin ?_) (torus_twin hJ (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2)))
    funext x
    ring
  have hn := positive_half hh _ ((sign_at i).mul (sign_at j))
  unfold corr gibbsProb
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  refine div_nonneg ?_ (gibbsPartition_pos _ _ _ _ _).le
  exact hn.trans_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end Susc
end
end IsingStability.Stopped

