import FrozenLimit

/-! # Row contraction at a fixed boundary and at the worst boundary -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem frozen_row_weighted (t C : ℝ)
    (hb : ∀ x : Spin ↥I, 2 * frozenTV J h β I τ t x ≤ C)
    (w : Spin ↥I → ℝ) :
    (∑ y, |∑ z, w z * (frozenKernel J h β I τ t z y - frozenGibbs J h β I τ y)|) ≤
      (∑ z, |w z|) * C := by
  refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [abs_mul, ← Finset.mul_sum]
  have hz := hb z
  rw [frozenTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hz
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem frozen_row_mono (s t C : ℝ) (hs : 0 ≤ s)
    (hb : ∀ x : Spin ↥I, 2 * frozenTV J h β I τ t x ≤ C)
    (x : Spin ↥I) :
    2 * frozenTV J h β I τ (s+t) x ≤ C := by
  have he (y : Spin ↥I) :
      frozenKernel J h β I τ (s+t) x y - frozenGibbs J h β I τ y =
        ∑ z, frozenKernel J h β I τ s x z * (frozenKernel J h β I τ t z y - frozenGibbs J h β I τ y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, frozenKernel_add,
      frozenKernel_sum J h β I τ s hs, one_mul]
  have hw := frozen_row_weighted J h β I τ t C hb (frozenKernel J h β I τ s x)
  simp only [abs_of_nonneg ((frozenKernel_mem J h β I τ s hs x _).1),
    frozenKernel_sum J h β I τ s hs, one_mul] at hw
  rw [frozenTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  simp only [he]
  exact hw

theorem frozen_row_product (hl : 3 ≤ L) (s t C : ℝ) (hs : 0 ≤ s)
    (hb : ∀ x : Spin ↥I, 2 * frozenTV J h β I τ t x ≤ C)
    (x : Spin ↥I) :
    2 * frozenTV J h β I τ (s+t) x ≤ 2 * frozenTV J h β I τ s x * C := by
  have he (y : Spin ↥I) :
      frozenKernel J h β I τ (s+t) x y - frozenGibbs J h β I τ y =
        ∑ z, (frozenKernel J h β I τ s x z - frozenGibbs J h β I τ z) *
          (frozenKernel J h β I τ t z y - frozenGibbs J h β I τ y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sub_mul, frozenKernel_sum J h β I τ s hs, frozenGibbs_sum, frozenKernel_add,
      frozenKernel_gibbs J h β I τ hl t, one_mul]
    ring
  simp only [frozenTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), he]
  exact frozen_row_weighted J h β I τ t C hb
    (fun z => frozenKernel J h β I τ s x z - frozenGibbs J h β I τ z)


variable (A : Finset (TorusSite d L))

theorem frozenWorst_mono : AntitoneOn (frozenWorst J h β A) (Set.Ici 0) := by
  intro s _ t _ hst
  refine frozenWorst_le J h β A t _ fun v x => ?_
  have hu := frozen_row_mono J h β (activeSites A) v (t-s) s (2*frozenWorst J h β A s)
    (sub_nonneg.mpr hst) (fun y => mul_le_mul_of_nonneg_left
      (frozenTV_le_worst J h β v A s y) (by norm_num)) x
  rw [sub_add_cancel] at hu
  linarith only [hu]

theorem frozenWorst_product (hl : 3 ≤ L) (s t : ℝ) (hs : 0 ≤ s) :
    2 * frozenWorst J h β A (s+t) ≤
      (2 * frozenWorst J h β A s) * (2 * frozenWorst J h β A t) := by
  rw [mul_comm 2 (frozenWorst _ _ _ _ (s+t)), ← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine frozenWorst_le J h β A _ _ fun v x => ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  refine (frozen_row_product J h β (activeSites A) v hl s t _ hs (fun y =>
    mul_le_mul_of_nonneg_left (frozenTV_le_worst J h β v A t y) (by norm_num)) x).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (frozenTV_le_worst J h β v A s x) (by norm_num))
    (mul_nonneg (by norm_num) (frozenWorst_nonneg J h β A t))

theorem frozenWorst_double (hl : 3 ≤ L) (s t : ℝ) (hs : 0 ≤ s)
    (hq : frozenWorst J h β A s ≤ 1/4) (ht : 2*s ≤ t) :
    frozenWorst J h β A t ≤ 1/8 := by
  refine (frozenWorst_mono J h β A (Set.mem_Ici.mpr (add_nonneg hs hs))
    (Set.mem_Ici.mpr (by linarith)) (show s+s ≤ t by linarith)).trans ?_
  nlinarith [frozenWorst_product J h β A hl s s hs, frozenWorst_nonneg J h β A s]

end
end IsingStability.Stopped

