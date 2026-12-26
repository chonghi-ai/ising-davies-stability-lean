import Censor31Flow
import StoppedDuhamel

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

def pull (I : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) :
    Obs d L →L[ℝ] (Spin ↥I → ℝ) where
  toFun f y := f (supportPatch (fun k => k ∈ I) x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ => continuous_apply _

theorem pull_generator (I : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) (f : Obs d L) :
    heatQ (frozenProb J h β I x) (pull I x f) = pull I x (part J h β I f) := by
  funext y
  rw [frozen_heatQ_apply]
  change _ = part J h β I f (supportPatch (fun k => k ∈ I) x y)
  rw [part_apply]
  conv_rhs => rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  change frozenRate J h β I x i y * (f (supportPatch (fun k => k ∈ I) x (fullFlip i y)) -
    f (supportPatch (fun k => k ∈ I) x y)) = _
  rw [frozenPatch_flip,flip_formula]
  rfl

theorem pull_obs (I : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) (i : ↥I) :
    pull I x (spinObs i.val) = spinObs i := by
  funext y
  exact congrArg spinSign (supportPatch_pos (fun k => k ∈ I) x y i.val i.property)

theorem last_eq (I : Finset (TorusSite d L)) (i : ↥I) (T : ℝ) (hT : 0 ≤ T) :
    evolveAt (part J h β I) T (spinObs i.val) = last J h β I i T := by
  funext x
  have he := no_flux_intertwines (heatQ (frozenProb J h β I x))
    (part J h β I) (pull I x) (pull_generator J h β I x) hT (spinObs i.val)
  rw [pull_obs] at he
  have hh : supportPatch (fun k => k ∈ I) x (fun j => x j.val) = x := by
    funext j
    by_cases hj : j ∈ I
    · exact supportPatch_pos _ _ _ _ hj
    exact supportPatch_neg _ _ _ _ hj
  have hu := congrFun he.symm (fun j => x j.val)
  change evolveAt (part J h β I) T (spinObs i.val)
    (supportPatch (fun k => k ∈ I) x (fun j => x j.val)) = _ at hu
  rw [hh] at hu
  exact hu

theorem final_gap (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (I : Finset (TorusSite d L))
    (i : ↥I) (t T : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T) :
    heatGap (torusProb J h β) (t+T) i.val ≤
      (evolveAt (heatQ (torusProb J h β)) t (last J h β I i T) (fun _ => true) -
       evolveAt (heatQ (torusProb J h β)) t (last J h β I i T) (fun _ => false)) / 2 := by
  have hf : Monotone (spinObs i.val) := fun _ _ hxy => spinSign_mono (hxy i.val)
  have he := flow J h β hl hJ hb I t T ht hT hf
  dsimp only at he
  rw [last_eq J h β I i T hT] at he
  exact div_le_div_of_nonneg_right (sub_le_sub he.1 he.2) (by norm_num)

end
end IsingStability.Stopped.Censor

