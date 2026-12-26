import InfluenceSharp
import InfluenceFrozen
import FrozenTV
import SpinOscillation
import ExactChain

/-!
# Single-neighbour influence and relaxation on arbitrary regions

The coefficient is computed from the finite list of neighbour counts.
Both inequalities remain valid when the exponent gives no decay.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def influenceRate (d : ℕ) (J h β : ℝ) := 1 - 2*(d:ℝ)*influenceMax d J h β

variable {d L b : ℕ} (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
include hJ hβ

theorem frozen_influence_decay (hl : 3 ≤ L) (I : Finset (TorusSite d L))
    (τ : Spin (TorusSite d L)) (t : ℝ) (ht : 0 ≤ t) (x : Spin ↥I) :
    frozenTV J h β I τ t x ≤ (I.card:ℝ) * Real.exp (-influenceRate d J h β*t) := by
  apply frozenTV_le hl
  have hh := heat_test_oscillation _ (2*(d:ℝ)*influenceMax d J h β)
    (frozenProb_mem J h β I τ) (frozenProb_mono J h β hJ hβ I τ)
    (frozen_influence_sum hl J h β hJ hβ I τ) t ht
  simpa only [Fintype.card_coe, influenceRate] using hh

theorem region_influence_decay (hl : 3 ≤ L) (A : Finset (TorusSite d L))
    (t : ℝ) (ht : 0 ≤ t) :
    frozenWorst J h β A t ≤ ((activeSites A).card:ℝ) * Real.exp (-influenceRate d J h β*t) :=
  frozenWorst_le J h β A t _ fun τ => frozen_influence_decay J h β hJ hβ hl _ τ t ht

theorem torus_influence_decay (d : ℕ) (hb : 3 ≤ b) (t : ℝ) (ht : 0 ≤ t) :
    uTorus d b hb J h β t ≤ Real.exp (-influenceRate d J h β*t) := by
  have hh := netSpin_decay (torusProb (d := d) (b := b) J h β) (2*(d:ℝ)*influenceMax d J h β)
    (torusProb_mem J h β) (torusProb_mono J h β hJ hβ)
    (torus_influence_sum hb J h β hJ hβ) t ht
  simp only [netSpin_contrast, ← uTorus_eq hb J h β t, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, torusSite_card] at hh
  have hp : 0 < (↑(b^d):ℝ) := by exact_mod_cast pow_pos (show 0 < b by omega) d
  exact (mul_le_mul_iff_right₀ hp).mp hh

theorem single_neighbour_influence (hd : 0 < d) (hl : 3 ≤ L) (hb : 3 ≤ b)
    (A : Finset (TorusSite d L)) (i : TorusSite d b) :
    IsGreatest {a : ℝ | ∃ k ∈ torusNbr i, ∃ σ : Spin (TorusSite d b),
      |torusProb J h β i σ - torusProb J h β i (fullFlip k σ)| = a}
      (influenceMax d J h β) ∧
    influenceMax d J h β ≤ Real.tanh (β*J) ∧
    (h = 0 → influenceMax d J h β = Real.tanh (2*β*J)/2) ∧
    ∀ t, 0 ≤ t →
      frozenWorst J h β A t ≤ ((activeSites A).card:ℝ) * Real.exp (-influenceRate d J h β*t) ∧
      uTorus d b hb J h β t ≤ Real.exp (-influenceRate d J h β*t) := by
  refine ⟨torus_influence_sharp hd hb J h β hJ hβ i, influenceMax_le d J h β hJ hβ, ?_,
    fun t ht => ⟨region_influence_decay J h β hJ hβ hl A t ht,
      torus_influence_decay J h β hJ hβ d hb t ht⟩⟩
  rintro rfl
  exact influenceMax_zero hd J β hJ hβ

theorem limit_influence_decay (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    uInfinity d J h β t ≤ Real.exp (-influenceRate d J h β*t) := by
  apply le_of_tendsto (torus_limit hd J h β hJ hβ t ht).2
  filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
  rw [sideGap_eq _ _ _ _ _ _ hb]
  exact torus_influence_decay J h β hJ hβ d hb t ht

theorem influence_relaxation (hd : 0 < d) (hc : 2*(d:ℝ)*influenceMax d J h β < 1) :
    GapRelaxation (uInfinity d J h β) := by
  refine ⟨1,influenceRate d J h β,one_pos,sub_pos.mpr hc,fun t ht => ?_⟩
  rw [one_mul]
  exact limit_influence_decay J h β hJ hβ hd t ht

theorem influence_stability (hd : 0 < d) (hc : 2*(d:ℝ)*influenceMax d J h β < 1)
    (κ : ℝ) (hk : 0 ≤ κ) : StableForAllBudgets d J h β κ :=
  stability_of_classical_relaxation hd J h β hJ hβ κ hk
    (influence_relaxation J h β hJ hβ hd hc)

theorem plane_influence_stability (hc : β*J < Real.log 3 / 4)
    (κ : ℝ) (hk : 0 ≤ κ) : StableForAllBudgets 2 J 0 β κ := by
  refine influence_stability J 0 β hJ hβ (by decide) ?_ κ hk
  norm_num
  exact (influence_plane_lt_one J β hJ hβ).mpr hc

theorem chain_attains_influence (hb : 3 ≤ b) (t : ℝ) :
    uTorus 1 b hb J 0 β t = Real.exp (-influenceRate 1 J 0 β*t) := by
  rw [influenceRate,Nat.cast_one,mul_one,influence_line_rate J β hJ hβ,uTorus_chain]

end
end IsingStability.Stopped

