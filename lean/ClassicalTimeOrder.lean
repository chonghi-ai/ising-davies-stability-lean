import ClassicalTV
import UpgradeDistance

/-!
# Comparing classical and quantum mixing times

The Gibbs mixing distance controls the variation distance of every
classical row at the same time. Apply that inequality at the attained
quantum mixing time. This preserves the normalization of both distances.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable (d b : ℕ) (hb : 3 ≤ b) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

include hb hJ hβ hk

theorem classical_time_le_quantum (δ : ℝ) (hδ : 0 < δ) :
    classicalTime d b J h β (δ / 2) ≤
      mixingTime (referenceGen d b J h β κ) (torusGibbs d b J h β) δ := by
  let T := mixingTime (referenceGen d b J h β κ) (torusGibbs d b J h β) δ
  obtain ⟨ht,he⟩ := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J h β κ hk) _
    (gibbs_stationary hb J h β κ hk) δ
    (gibbs_time_exists (d := d) hb J h β κ hJ hβ hk δ hδ) T le_rfl
  unfold classicalTime
  refine csInf_le ⟨0, fun _ hu => hu.1⟩ ⟨ht,fun x => ?_⟩
  have hw := (classical_tv_le_distance J h β hb κ T hk ht x).trans he
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr hw

theorem classical_time_le_gibbs :
    classicalTime d b J h β (1/4) ≤ gibbsHalfTime d J h β κ b := by
  have he := classical_time_le_quantum d b hb J h β κ hJ hβ hk (1/2) (by norm_num)
  rw [show (1/2:ℝ)/2 = 1/4 by norm_num] at he
  exact he

end
end IsingStability.Stopped
