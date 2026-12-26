import Good31Local
import Censor31Reset

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

open Filter Topology
variable {d r L : ℕ} {J h β T t : ℝ}

theorem spread_limit (d r : ℕ) (J h β : ℝ) :
    Tendsto (spread d r J h β) atTop (𝓝 (cubeSpread d J h β r)) :=
  (Censor.reset_limit (by omega) J h β (phaseCube d r) (phaseOrigin d r) true).sub
    (Censor.reset_limit (by omega) J h β (phaseCube d r) (phaseOrigin d r) false)

theorem terminal_time (he : volume d r * cubeSpread d J h β r < 1) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧ volume d r * spread d r J h β T < 1 :=
  (eventually_gt_atTop 0).and (((spread_limit d r J h β).const_mul (volume d r)).eventually
    (gt_mem_nhds he))

theorem half (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : volume d r * cubeSpread d J h β r < 1) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      (∀ t, 0 ≤ t → uInfinity d J h β (t+T) ≤ uInfinity d J h β t / 2) ∧
      (∀ L : ℕ, ∀ hl : 2*r+3 ≤ L, ∀ t, 0 ≤ t →
        uTorus d L (by omega) J h β (t+T) ≤ uTorus d L (by omega) J h β t / 2) := by
  filter_upwards [terminal_time he] with T hT
  have hs {x : ℝ} (hx : 0 ≤ x) : volume d r * spread d r J h β T * x / 2 ≤ x / 2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left hx hT.2.le) (by norm_num)
  exact ⟨hT.1,fun _ ht => (infinite hd hJ hb r ht hT.1.le).trans
    (hs (uInfinity_mem (torus_pair_comparison hd J h β hJ hb) hJ hb _ ht).1),
    fun _ hl _ ht => (finite hl d hJ hb ht hT.1.le).trans
      (hs (uTorus_mem _ _ (by omega) _ _ _ _ hJ hb ht).1)⟩

theorem relaxation (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hs : OneBox d J h β) :
    GapRelaxation (uInfinity d J h β) := by
  obtain ⟨r,he⟩ := hs
  obtain ⟨T,hT,ht,_⟩ := (half hd hJ hb he).exists
  exact ⟨2,Real.log 2 / T,by norm_num,div_pos (Real.log_pos (by norm_num)) hT,
    half_exp (fun _ ha => (uInfinity_mem (torus_pair_comparison hd J h β hJ hb)
      hJ hb _ ha).2) hT ht⟩

theorem point_relax (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hs : PointCDR d (β*J) |β*h|) : GapRelaxation (uInfinity d J h β) :=
  relaxation hd hJ hb (single hs)

end
end IsingStability.Stopped.Good
