import RegionSharp
import FrozenThreshold
import Corollary53

/-! # One restricted distance for both baths -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

def restrictionLimit : EndBlock (Spin ↥A) :=
  if κ = 0 then regionXi J h β A (fieldLabel A) else regionXi J h β A id

def regionD := mixingDistance (flowLinear (regionSubsystem J h β κ A))
  (restrictionLimit J h β κ A)

def maskCost (κ : ℝ) (A : Finset (TorusSite d L)) : ℝ :=
  if κ = 0 then 3 * (activeSites A).card else A.card

def maskRate (d : ℕ) (J h β κ : ℝ) :=
  if κ = 0 then rateFloor d J h β else 2 * κ

theorem maskCost_bounds :
    0 ≤ maskCost κ A ∧ maskCost κ A ≤ 3 * (A.card : ℝ) := by
  have hu : (activeSites A).card ≤ A.card := Finset.card_filter_le _ _
  have hv : ((activeSites A).card : ℝ) ≤ A.card := by exact_mod_cast hu
  unfold maskCost
  split <;> constructor <;> first | positivity | linarith [Nat.cast_nonneg (α := ℝ) A.card]

include hk in
theorem maskRate_pos (d : ℕ) : 0 < maskRate d J h β κ := by
  unfold maskRate
  split
  · exact rateFloor_pos _ _ _ _
  · rename_i hne
    exact mul_pos (by norm_num) (lt_of_le_of_ne hk (Ne.symm hne))

include hl hJ hb hk

theorem restriction_limit (M : Block (Spin ↥A)) :
    Tendsto (fun t => flowLinear (regionSubsystem J h β κ A) t M)
      atTop (𝓝 (restrictionLimit J h β κ A M)) := by
  by_cases hz : κ = 0
  · subst κ
    simpa only [restrictionLimit,ite_true] using (proposition_72 J h β A hl hJ hb).limit M
  simpa only [restrictionLimit,ite_eq_right hz] using
    (proposition_71 J h β κ A hl (lt_of_le_of_ne hk (Ne.symm hz))).limit M

theorem restriction_projection :
    StateProjection (flowLinear (regionSubsystem J h β κ A)) (restrictionLimit J h β κ A) :=
  projection_of_limit _ (gkls_semigroup _ (regionSubsystem_gkls J h β κ A hk)) _
    fun M _ => restriction_limit J h β κ A hl hJ hb hk M

theorem regionD_bounds (t : ℝ) (ht : 0 ≤ t) :
    2 * frozenWorst J h β A t ≤ regionD J h β κ A t ∧
    regionD J h β κ A t ≤ maskCost κ A * Real.exp (-maskRate d J h β κ * t) +
      2 * frozenWorst J h β A t := by
  by_cases hz : κ = 0
  · subst κ
    simpa only [regionD,restrictionLimit,maskRate,maskCost,ite_true] using
      (proposition_72 J h β A hl hJ hb).distance t ht
  simpa only [regionD,restrictionLimit,maskRate,maskCost,ite_eq_right hz] using
    (proposition_71 J h β κ A hl (lt_of_le_of_ne hk (Ne.symm hz))).distance t ht

theorem regionD_mono : AntitoneOn (regionD J h β κ A) (Set.Ici 0) :=
  (mixing_at_successive_times _ _ (gkls_semigroup _ (regionSubsystem_gkls J h β κ A hk))
    (restriction_projection J h β κ A hl hJ hb hk)).1

theorem regionD_limit : Tendsto (regionD J h β κ A) atTop (𝓝 0) := by
  have hp := maskRate_pos J h β κ hk d
  have hu := (decay_limit (maskCost κ A) _ hp).add ((frozenWorst_limit hl J h β A).const_mul 2)
  rw [mul_zero,add_zero] at hu
  exact squeeze_zero' ((eventually_ge_atTop 0).mono fun t ht =>
    (mul_nonneg (by norm_num) (frozenWorst_nonneg J h β A t)).trans
      (regionD_bounds J h β κ A hl hJ hb hk t ht).1)
    ((eventually_ge_atTop 0).mono fun t ht => (regionD_bounds J h β κ A hl hJ hb hk t ht).2) hu

end
end IsingStability.Stopped

