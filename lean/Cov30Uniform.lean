import Cov30Limit
import Cov30Optimize

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Wing
variable {d L : ℕ} {J h β : ℝ}

theorem uniform_log (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ z : Spin (TorusSite d L))
    {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j)
    (hr : Susc.corr J β i j ≤ 1/2) :
    |Real.log (Wing.two (Wing.pin J h β I τ) z i j) -
      Real.log (Wing.one (Wing.pin J h β I τ) z i * Wing.one (Wing.pin J h β I τ) z j)| ≤
      8 * Susc.corr J β i j := by
  have hp := rateFloor_pos d J h β
  exact optimize_log (hp.trans_le (one_floor J h β I τ z hl hJ hb hi))
    (hp.trans_le (one_floor J h β I τ z hl hJ hb hj))
    ((sq_pos_of_pos hp).trans_le (two_floor J h β I τ z hl hJ hb hi hj hn))
    (Susc.corr_nonneg hJ hb _ _) hr (tilt_frozen hl hJ hb I τ z hi hj)

end
end IsingStability.Stopped.DSS
