import ThinSpin
import ThinOrder
import ThinReflection
import SlabGeoCompare
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Thermodynamic plus magnetisation from ordered boxes -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {n m N M : ℕ} (d : ℕ) (J β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β)

def slabMag (hN : 2*n+5 ≤ N) (b : Bool) : ℝ :=
  thinMean J (2*J) β (slabCore d N n) (slabSide b) (slabCentre d hN)

def boxPlus (n : ℕ) : ℝ := slabMag d J β (n := n) (N := 2*n+5) le_rfl true

def slabMStar : ℝ := ⨅ n, boxPlus d J β n

theorem slabMag_neg (hN : 2*n+5 ≤ N) :
    slabMag d J β hN false = -slabMag d J β hN true :=
  thinReflect_spin J (2*J) β (slabCore d N n) (slabSide false) (slabSide true)
    (by omega) (slabProb_flip J β hN) (slabCentre d hN)

theorem boxPlus_mem (n : ℕ) : boxPlus d J β n ∈ Set.Icc (-1:ℝ) 1 :=
  thinMean_mem _ _ _ _ _ _

theorem boxPlus_bdd : BddBelow (Set.range (boxPlus d J β)) :=
  ⟨-1,by rintro _ ⟨n,rfl⟩; exact (boxPlus_mem d J β n).1⟩

theorem slabMStar_le (n : ℕ) : slabMStar d J β ≤ boxPlus d J β n :=
  ciInf_le (boxPlus_bdd d J β) n

theorem slabMStar_le_one : slabMStar d J β ≤ 1 :=
  (slabMStar_le d J β 0).trans (boxPlus_mem d J β 0).2

include hJ hb

theorem slabMag_mono (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M) (hn : n ≤ m) :
    slabMag d J β hM true ≤ slabMag d J β hN true := by
  have hQ := thinMean_limit J (2*J) β (slabCore d M m) (slabSide true)
    (slabCentre d hM) (by omega) true
  have hP := thinMean_limit J (2*J) β (slabCore d N n) (slabSide true)
    (slabCentre d hN) (by omega) true
  refine le_of_tendsto_of_tendsto hQ hP ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he := thin_heat_order (slabEmbed (N := N) d hM hn)
    _ _ (frozenProb_mem J (2*J) β _ (slabSide true))
    (frozenProb_mem J (2*J) β _ (slabSide true))
    (slabProb_compare J β hJ hb hN hM hn) (slabCentre d hN) t ht
  rwa [slabEmbed_centre d hN hM hn] at he

theorem slabMag_intrinsic (hN : 2*n+5 ≤ N) : slabMag d J β hN true = boxPlus d J β n :=
  le_antisymm (slabMag_mono d J β hJ hb le_rfl hN le_rfl)
    (slabMag_mono d J β hJ hb hN le_rfl le_rfl)

theorem boxPlus_antitone : Antitone (boxPlus d J β) :=
  fun _ _ hn => slabMag_mono d J β hJ hb le_rfl le_rfl hn

theorem slabMStar_limit : Tendsto (boxPlus d J β) atTop (𝓝 (slabMStar d J β)) :=
  tendsto_atTop_ciInf (boxPlus_antitone d J β hJ hb) (boxPlus_bdd d J β)

theorem slabMag_bound (hN : 2*n+5 ≤ N) :
    slabMStar d J β ≤ slabMag d J β hN true ∧
    slabMag d J β hN false ≤ -slabMStar d J β := by
  rw [slabMag_neg,slabMag_intrinsic d J β hJ hb]
  exact ⟨slabMStar_le d J β n,neg_le_neg (slabMStar_le d J β n)⟩

end
end IsingStability.Stopped

