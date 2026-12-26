import PhaseTransfer
import ThinSpin

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

open Filter Topology

variable {d L : ℕ} {J h β : ℝ}

theorem nested (hJ : 0 ≤ J) (hb : 0 ≤ β) (i : TorusSite d L)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Spin (TorusSite d L)) :
    let Q := heatQ (torusProb (d := d) (b := L) J h β)
    evolveAt Q (s+t) (spinObs i) x ∈ Set.Icc
      (evolveAt Q t (spinObs i) (fun _ => false)) (evolveAt Q t (spinObs i) (fun _ => true)) := by
  let p := torusProb (d := d) (b := L) J h β
  have ho := heat_order p (torusProb_mem J h β) (torusProb_mono J h β hJ hb)
    t ht (spinObs i) (fun _ _ hxy => spinSign_mono (hxy i))
  have hv := heat_observable_bounds p (torusProb_mem J h β) s hs _ _
    (evolveAt (heatQ p) t (spinObs i))
    (fun z => ⟨ho (show (fun _ => false) ≤ z from fun _ => Bool.false_le _),
      ho (show z ≤ (fun _ => true) from fun _ => Bool.le_true _)⟩) x
  dsimp only
  unfold evolveAt
  rw [EntryFlow.exp_add (heatQ (torusProb (d := d) (b := L) J h β)) s t]
  exact hv

theorem cross_time (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    phaseMean d J h β false t ≤ phaseMean d J h β true s := by
  refine le_of_tendsto_of_tendsto (sideMean_tendsto hd J h β false t ht)
    (sideMean_tendsto hd J h β true s hs) ?_
  filter_upwards [eventually_ge_atTop (3:ℕ)] with L hl
  let i : TorusSite d L := fun _ => ⟨0,by omega⟩
  rw [sideMean_eq hl J h β false t i,sideMean_eq hl J h β true s i]
  have he := (nested (h := h) hJ hb i t s ht hs (fun _ => true)).1
  rw [add_comm s t] at he
  exact he.trans (nested hJ hb i s t hs ht (fun _ => true)).2

theorem centre (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ) :
    ∃ z : ℝ, ∀ t, 0 ≤ t → z ∈ Set.Icc (phaseMean d J h β false t) (phaseMean d J h β true t) := by
  let S := phaseMean d J h β false '' Set.Ici 0
  have hs (s : ℝ) (hs : 0 ≤ s) : phaseMean d J h β true s ∈ upperBounds S := by
    rintro _ ⟨t,ht,rfl⟩
    exact cross_time hd hJ hb ht hs
  have hn : S.Nonempty := ⟨_,0,(le_refl (0:ℝ)),rfl⟩
  exact ⟨sSup S,fun t ht => ⟨le_csSup ⟨_,hs 0 le_rfl⟩ ⟨t,ht,rfl⟩,csSup_le hn (hs t ht)⟩⟩

theorem mean_of_gap (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : GapRelaxation (uInfinity d J h β)) : MeanRelaxation (phaseMean d J h β) := by
  obtain ⟨z,hz⟩ := centre hd hJ hb h
  obtain ⟨C,c,hC,hc,hu⟩ := he
  refine ⟨z,2*C,c,by positivity,hc,fun b t ht => ?_⟩
  have hg := phaseMean_gap hd J h β hJ hb t ht
  have hv := hz t ht
  cases b <;> apply abs_le.mpr <;> constructor <;> linarith only [hg,hv.1,hv.2,hu t ht]

theorem mean_iff_gap (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ) :
    MeanRelaxation (phaseMean d J h β) ↔ GapRelaxation (uInfinity d J h β) :=
  ⟨phase_mean_relaxation hd _ _ _ hJ hb,mean_of_gap hd hJ hb⟩

end
end IsingStability.Stopped.Censor
