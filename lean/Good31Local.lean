import Good31Union
import Good31Static
import Good31Compare
import Censor31Frozen

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

variable {d L r : ℕ} {J h β : ℝ} (hl : 2*r+3 ≤ L)

theorem locality (J h β T : ℝ) (x y : Spin (TorusSite d L))
    (he : ∀ z, x (liftSite hl d z) = y (liftSite hl d z)) :
    Censor.last J h β (area hl d) (centreMap hl d (phaseOrigin d r)) T y =
    Censor.last J h β (area hl d) (centreMap hl d (phaseOrigin d r)) T x := by
  have hp : pull hl x = pull hl y := funext he
  have hq : frozenProb J h β (area hl d) x = frozenProb J h β (area hl d) y := by
    funext i a
    obtain ⟨j,rfl⟩ := (centreMap hl d).surjective i
    rw [rule,rule,hp]
  have hz : (fun i : ↥(area hl d) => x i.val) = (fun i => y i.val) := by
    funext i
    obtain ⟨j,rfl⟩ := (centreMap hl d).surjective i
    exact he j.val
  unfold Censor.last
  rw [hq,hz]

theorem finite (d : ℕ) (hJ : 0 ≤ J) (hb : 0 ≤ β) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T) :
    uTorus d L (by omega) J h β (t+T) ≤
      volume d r * spread d r J h β T * uTorus d L (by omega) J h β t / 2 := by
  let i := centreMap hl d (phaseOrigin d r)
  have hbnd (x y : Spin (TorusSite d L)) :
      Censor.last J h β (area hl d) i T y - Censor.last J h β (area hl d) i T x ≤
      spread d r J h β T := sub_le_sub (upper hl hJ hb y hT) (lower hl hJ hb x hT)
  have hnn : 0 ≤ spread d r J h β T := by
    simpa only [sub_self] using hbnd (fun _ => true) (fun _ => true)
  have hv : (Fintype.card (PhaseBox d r) : ℝ) = volume d r := by
    simp [PhaseBox,TorusSite,volume]
  rw [uTorus_eq _ J h β _ i.val,← hv]
  exact (Censor.final_gap J h β (by omega) hJ hb _ i t T ht hT).trans
    (union (liftSite hl d) hnn _ hbnd (locality hl J h β T) (by omega) hJ hb ht)

open Filter Topology
theorem infinite (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (r : ℕ) {t T : ℝ}
    (ht : 0 ≤ t) (hT : 0 ≤ T) :
    uInfinity d J h β (t+T) ≤ volume d r * spread d r J h β T * uInfinity d J h β t / 2 := by
  have hv := sideGap_tendsto (torus_pair_comparison hd J h β hJ hb)
  refine le_of_tendsto_of_tendsto (hv _ (add_nonneg ht hT))
    (((hv t ht).const_mul (volume d r * spread d r J h β T)).div_const 2) ?_
  filter_upwards [eventually_ge_atTop (2*r+3)] with L hl
  simp only [sideGap_eq _ _ _ _ _ L (by omega)]
  exact finite hl d hJ hb ht hT

end
end IsingStability.Stopped.Good
