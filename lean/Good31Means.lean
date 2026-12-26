import Good31Half
import Censor31Means

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section
variable {d : ℕ} {J h β : ℝ}

theorem mean_box (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hs : OneBox d J h β) :
    MeanRelaxation (phaseMean d J h β) :=
  Censor.mean_of_gap hd hJ hb (relaxation hd hJ hb hs)

theorem weak_to_mean (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hw : MOWeakMixing d J h β) : MeanRelaxation (phaseMean d J h β) :=
  mean_box hd hJ hb (one_of_weak hw)

end
end IsingStability.Stopped.Good
