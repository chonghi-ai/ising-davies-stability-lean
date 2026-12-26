import Good31Interpolate
import Good31Tail
import Minus31Final

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section
open Filter Topology Susc.Free
variable {K h : ℝ}

theorem squares (d : ℕ) (hK : 0 ≤ K) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, cubeSpread d K h 1 (4*n^2) ≤ 2 * Real.exp (-(speed h/2)*(n:ℝ)^2) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),vertex_guard d,price_guard d (SL.FK.act K) hh,
    plus_tail d hh,minus_tail d hh] with n hn hv hg h1 h2
  have hp := (Light.plus_bound d (2*n^2) hK hh.le).trans h1
  have hm := (SL.Minus.minus_free hK hh.le hn rfl hv hg).trans h2
  have hc := Light.plus_mono d (by omega : 2*n^2 ≤ 4*n^2) hK h
  unfold cubeSpread
  linarith only [hp,hm,hc]

theorem all_radii (d : ℕ) (hK : 0 ≤ K) (hh : 0 < h) :
    ∀ᶠ r : ℕ in atTop, cubeSpread d K h 1 r ≤
      2 * Real.exp (-(speed h/64)*(2*(r:ℝ)+1)) :=
  interpolate hK (speed_pos hh) (squares d hK hh)

theorem point_cdr (d : ℕ) (hK : 0 ≤ K) (hh : 0 < h) : PointCDR d K h :=
  ⟨2,speed h/64,by norm_num,div_pos (speed_pos hh) (by norm_num),all_radii d hK hh⟩

theorem cdr (d : ℕ) : CDRInput d := fun _ _ hK hh => point_cdr d hK.le hh

end
end IsingStability.Stopped.Good
