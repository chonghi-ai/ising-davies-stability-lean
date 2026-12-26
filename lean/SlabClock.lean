import SlabPlus
import ThinJoint

/-! # The horizontal boundary signal and its exact Poisson majorant -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {n N : ℕ} (d : ℕ) (J β : ℝ) (hN : 2*n+5 ≤ N)

def slabRefresh (d N n : ℕ) (J β : ℝ) (b : Bool) :=
  frozenProb J (2*J) β (slabCore d N n) (slabSide b)

def slabMarks (d N n : ℕ) (J β : ℝ) := heatThresholds (slabRefresh d N n J β false) ∪
  heatThresholds (slabRefresh d N n J β true)

def slabRisk (t : ℝ) :=
  thinClockRisk (slabMarks d N n J β) (slabRefresh d N n J β false)
    (slabRefresh d N n J β true) (slabCentre d hN) t

def slabRun (t : ℝ) (b : Bool) :=
  evolveAt (heatQ (slabRefresh d N n J β b)) t (spinObs (slabCentre d hN)) (fun _ => true)

def slabError (d n : ℕ) (t : ℝ) := speedTerm d (n+1) t / (↑(2*d) : ℝ)

theorem slab_common_clock (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    slabRisk d J β hN t ≤ slabError d n t ∧
    |slabRun d J β hN t false - slabRun d J β hN t true| ≤ 2 * slabRisk d J β hN t := by
  let p := slabRefresh d N n J β false
  let q := slabRefresh d N n J β true
  let s := slabMarks d N n J β
  have hs := thinBins_valid p q (frozenProb_mem _ _ _ _ _) (frozenProb_mem _ _ _ _ _)
  have h1 : 1 ∈ s := Finset.mem_union_left _ (heatThresholds_one p)
  have hg := thinClock_factorial s p q slabNbr (slabDepth hN) (2*d) n
    (slabCentre d hN) (by positivity) slabNbr_card (slabDepth_step hN)
    (slabProb_local J β hN) (slabDepth_centre d hN) hs h1 t ht
  exact ⟨hg.2,thinClock_means s p q (slabCentre d hN) hs h1
    (fun i x => Finset.mem_union_left _ (heatThresholds_mem p i x))
    (fun i x => Finset.mem_union_right _ (heatThresholds_mem q i x)) t ht hg.1 true⟩

theorem slab_signal (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    slabMStar d J β - 2 * slabError d n t ≤ slabRun d J β hN t false := by
  have hu : slabMag d J β hN true ≤ slabRun d J β hN t true :=
    thinMean_le_top _ _ _ _ _ _ (by omega) hJ hb t ht
  obtain ⟨h1,h2⟩ := slab_common_clock d J β hN hd t ht
  linarith only [hu,h1,(abs_le.mp h2).1,(slabMag_bound d J β hJ hb hN).1]

include hN in
theorem slab_classical (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    2 * slabMStar d J β - 2 * slabError d n t ≤
    2 * frozenWorst J (2*J) β (slabArea d N n) t := by
  have htv : slabRun d J β hN t false - slabMag d J β hN false ≤
      2 * frozenTV J (2*J) β (slabCore d N n) (slabSide false) t (fun _ => true) :=
    (abs_le.mp (thinMean_tv J (2*J) β (slabCore d N n) (slabSide false)
      (slabCentre d hN) t (fun _ => true))).2
  have hw := frozenTV_le_worst J (2*J) β (slabSide false) (slabArea d N n) t (fun _ => true)
  rw [slabActive d hN] at hw
  linarith only [htv,hw,slab_signal d J β hN hd hJ hb t ht,(slabMag_bound d J β hJ hb hN).2]

end
end IsingStability.Stopped

