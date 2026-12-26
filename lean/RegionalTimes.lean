import RegionalDistance

/-! # Attained closed thresholds including zero mixing time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

open scoped Matrix.Norms.L2Operator

def closedHit (D : ℝ → ℝ) (δ : ℝ) := sInf {t : ℝ | 0 ≤ t ∧ D t ≤ δ}

theorem closedHit_le_iff (D : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hd : Tendsto D atTop (𝓝 0)) (hm : AntitoneOn D (Set.Ici 0))
    (hc : IsClosed {t | 0 ≤ t ∧ D t ≤ δ}) (t : ℝ) :
    closedHit D δ ≤ t ↔ 0 ≤ t ∧ D t ≤ δ := by
  have hlo : BddBelow {t | 0 ≤ t ∧ D t ≤ δ} := ⟨0, fun _ h => h.1⟩
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (hd.eventually (gt_mem_nhds hδ))).exists
  have ha : 0 ≤ closedHit D δ ∧ D (closedHit D δ) ≤ δ :=
    hc.csInf_mem ⟨u,hu,he.le⟩ hlo
  exact ⟨fun ht => ⟨ha.1.trans ht, (hm ha.1 (ha.1.trans ht) ht).trans ha.2⟩,
    fun h => csInf_le hlo h⟩

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

def regionHalf := closedHit (regionD J h β κ A) (1/2)
def frozenQuarter := closedHit (frozenWorst J h β A) (1/4)

theorem frozenTV_continuous (I : Finset (TorusSite d L)) (v : Spin (TorusSite d L)) (x : Spin ↥I) :
    Continuous (fun t => frozenTV J h β I v t x) := by
  have he (y : Spin ↥I) :
      Continuous (fun t => evolveAt (heatQ (frozenProb J h β I v)) t (Pi.single y 1)) :=
    continuous_iff_continuousAt.mpr fun t => (evolveAt_deriv _ t _).continuousAt
  exact (continuous_finsetSum _ fun y _ =>
    (((continuous_apply x).comp (he y)).sub (continuous_const (y := frozenGibbs J h β I v y))).abs).div_const 2

theorem frozenWorst_le_iff (t δ : ℝ) :
    frozenWorst J h β A t ≤ δ ↔ ∀ v x, frozenTV J h β (activeSites A) v t x ≤ δ :=
  ⟨fun him v x => (frozenTV_le_worst J h β v A t x).trans him, frozenWorst_le J h β A t δ⟩

include hl in
theorem frozenQuarter_le (t : ℝ) :
    frozenQuarter J h β A ≤ t ↔ 0 ≤ t ∧ frozenWorst J h β A t ≤ 1/4 := by
  apply closedHit_le_iff _ _ (by norm_num) (frozenWorst_limit hl J h β A) (frozenWorst_mono _ _ _ _)
  simp only [frozenWorst_le_iff,Set.ofPred_and,Set.ofPred_forall]
  exact isClosed_Ici.inter (isClosed_iInter fun v => isClosed_iInter fun x =>
    isClosed_le (frozenTV_continuous J h β _ v x) continuous_const)

include hl hJ hb hk

set_option maxHeartbeats 500000 in
theorem regionHalf_le (t : ℝ) :
    regionHalf J h β κ A ≤ t ↔ 0 ≤ t ∧ regionD J h β κ A t ≤ 1/2 := by
  apply closedHit_le_iff _ _ (by norm_num) (regionD_limit J h β κ A hl hJ hb hk)
    (regionD_mono J h β κ A hl hJ hb hk)
  let D := regionSubsystem J h β κ A
  let X := restrictionLimit J h β κ A
  have he (s : ℝ) : (0 ≤ s ∧ regionD J h β κ A s ≤ 1/2) ↔
      0 ≤ s ∧ ∀ ρ, IsState ρ → traceNorm (EntryFlow.flow D s ρ - X ρ) ≤ 1/2 := by
    apply and_congr_right
    intro hs
    exact ⟨fun him ρ hρ => (mixing_test _ _ (gkls_semigroup D (regionSubsystem_gkls _ _ _ _ _ hk))
      (restriction_projection J h β κ A hl hJ hb hk) s hs ρ hρ).trans him, fun hbound => mixing_le (flowLinear D) X s (1/2) hbound⟩
  simp only [he,Set.ofPred_and,Set.ofPred_forall]
  refine isClosed_Ici.inter (isClosed_iInter fun ρ => isClosed_iInter fun _ => ?_)
  exact (isClosed_traceNorm_le _ _).preimage
    ((orbit_continuous D ρ).sub (continuous_const (y := X ρ)))

end
end IsingStability.Stopped

