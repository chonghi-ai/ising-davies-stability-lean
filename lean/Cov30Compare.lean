import Cov30Identity

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

variable (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) (hJ : ∀ i j, 0 ≤ J i j)
  {i o : V} (hi : i ∈ S) (ho : o ∈ S)
include hs hd hJ hi ho

theorem influence :
    0 ≤ (cond J S g i true o - cond J S g i false o)/2 ∧
    (cond J S g i true o - cond J S g i false o)/2 ≤ pair J S 0 i o := by
  have hc := dss J (S.erase i) hs hd hJ (J i) (fun j _ => hJ i j)
  have he := cond_compare J S g (h := 0) ho (by rwa [zero_add])
  have hf : cond J S (-g) i true o = -cond J S g i false o := by
    by_cases h : o = i
    · norm_num [cond,h,spinSign]
    simp only [cond,h,↓reduceIte,addSpin_true,addSpin_false]
    rw [show -g+J i = -(g-J i) by abel,mag_neg]
  rw [add_zero,add_zero,hf] at he
  rw [pair_zero J S hs hd hi]
  constructor <;> linarith [he.1,he.2]

theorem scaled_cov :
    0 ≤ covariance J S g i o ∧ covariance J S g i o ≤
      (1-(mag J S g i)^2) * pair J S 0 i o := by
  have hp := sub_nonneg.mpr (mag_sq J S g hs hd hi)
  have he := influence J S g hs hd hJ hi ho
  rw [cov_split J S g hs hd hi]
  exact ⟨mul_nonneg hp he.1,mul_le_mul_of_nonneg_left he.2 hp⟩

theorem abs_cov : |covariance J S g i o| ≤ pair J S 0 i o := by
  have he := scaled_cov J S g hs hd hJ hi ho
  have hp := influence J S g hs hd hJ hi ho
  rw [abs_of_nonneg he.1]
  exact he.2.trans (mul_le_of_le_one_left (hp.1.trans hp.2) (sub_le_self _ (sq_nonneg _)))

end
end IsingStability.Stopped.DSS
