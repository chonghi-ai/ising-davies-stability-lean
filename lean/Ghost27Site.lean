import Ghost27Gauge
import Plus27Site

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

theorem ghost_site (J β : ℝ) (i : ↥(cube d N)) :
    corr p0 q0 (β*J) (H d N) (some i) none = sitePlus J β (embed d N i) := by
  rw [corr,← (ungauge d N).sum_comp,← (ungauge d N).sum_comp (fun y =>
    Real.exp (logWt p0 q0 (β*J) (H d N) y))]
  simp only [gauge_log,gauge_obs,Fintype.sum_prod_type,Fintype.sum_bool,← two_mul]
  rw [mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num),sitePlus,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slabBoxBoltzmann,bdNormalize,div_mul_eq_mul_div,mul_comm]

theorem ghost_centre (J β : ℝ) (i : ↥(cube d N)) (hi : i.val = 0) :
    corr p0 q0 (β*J) (H d N) (some i) none = boxPlus d J β N := by
  rw [ghost_site,embed_zero i hi,sitePlus_centre]

end Susc.Free.SL
end
end IsingStability.Stopped
