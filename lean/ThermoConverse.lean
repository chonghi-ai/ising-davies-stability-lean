import ThermoWindow
import ThermoUpgrade

/-!
# Exponential relaxation follows from stability at a single budget

Use the empty perturbation to control every finite torus, then take a
linear comparison side at each time. The rate q may be chosen strictly
below the finite-volume rate c, as close to c as desired.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def GapRelaxation (f : ℝ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → f t ≤ C * Real.exp (-c*t)

def thermoPrefactor (d : ℕ) (c q : ℝ) : ℝ :=
  8*(2*thermoSlope d c/((c-q)/(d:ℝ))+7)^d+1

theorem thermoPrefactor_pos {d : ℕ} (hd : 0 < d) (c q : ℝ)
    (hc : 0 < c) (hq : q < c) : 0 < thermoPrefactor d c q := by
  have hm := thermoSlope_pos d c hc
  have h := sub_pos.mpr hq
  unfold thermoPrefactor
  positivity

theorem thermo_rate_transfer {d : ℕ} (hd : 0 < d) {J h β : ℝ}
    (hp : PairComparison d J h β) (c : ℝ) (hc : 0 < c)
    (hu : ∀ (b : ℕ) (hb : 3 ≤ b) (t : ℝ), 0 ≤ t →
      uTorus d b hb J h β t ≤ 8*((b^d:ℕ):ℝ)*Real.exp (-c*t))
    (q : ℝ) (hq : q < c) (t : ℝ) (ht : 0 ≤ t) :
    uInfinity d J h β t ≤ thermoPrefactor d c q * Real.exp (-q*t) := by
  let γ := (c-q)/(d:ℝ)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hq) (by positivity)
  have he : (d:ℝ)*γ ≤ c-q := (mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).le
  obtain ⟨b,hb,hb',hw⟩ := thermo_window hp c hc t ht
  have hvol := thermo_volume_bound d b c q γ t hc hγ ht he hb'
  have hterm : Real.exp (-c*t) ≤ Real.exp (-q*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq.le) ht)
  change uInfinity d J h β t ≤ (8*(2*thermoSlope d c/γ+7)^d+1)*Real.exp (-q*t)
  linarith only [(abs_le.mp hw).1, hu b hb t ht, hvol, hterm]

theorem empty_family_gap {d b : ℕ} (hb : 3 ≤ b) (J h β κ H c : ℝ) (hk : 0 ≤ κ)
    (hH : 0 ≤ H) (hs : SizeEstimate d b J h β κ H 0 c) (t : ℝ) (ht : 0 ≤ t) :
    uTorus d b hb J h β t ≤ 8*((b^d:ℕ):ℝ)*Real.exp (-c*t) := by
  obtain ⟨σ,_,hu,hm⟩ := empty_family_mixing J h β κ H c hH hs
  rw [← hu _ (gibbs_stationary hb J h β κ hk)] at hm
  exact (uTorus_le_distance d b hb J h β κ t hk ht).trans (hm t ht)

variable {d : ℕ} (hd : 0 < d) (J h β κ : ℝ) (hk : 0 ≤ κ)
    (hp : PairComparison d J h β)

include hd hk hp

theorem limit_rates_of_stability (H : ℝ) (hH : 0 < H) (hs : UniformStability d J h β κ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, q < c → ∀ t : ℝ, 0 ≤ t →
      uInfinity d J h β t ≤ thermoPrefactor d c q * Real.exp (-q*t) := by
  obtain ⟨_,c,hε,hc,hu⟩ := hs
  refine ⟨c,hc,thermo_rate_transfer hd hp c hc ?_⟩
  intro b hb
  exact empty_family_gap hb J h β κ H c hk hH.le (hu b hb 0 le_rfl hε.le)

theorem limit_relaxation_of_stability (H : ℝ) (hH : 0 < H)
    (hs : UniformStability d J h β κ H) : GapRelaxation (uInfinity d J h β) := by
  obtain ⟨c,hc,ht⟩ := limit_rates_of_stability hd J h β κ hk hp H hH hs
  have hq : c/2 < c := by linarith
  exact ⟨_,c/2,thermoPrefactor_pos hd c _ hc hq,by positivity,ht (c/2) hq⟩

theorem limit_relaxation_iff_stable (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    GapRelaxation (uInfinity d J h β) ↔ StableForAllBudgets d J h β κ := by
  constructor
  · rintro ⟨C,c,hC,hc,he⟩
    exact stability_of_limit_relaxation hd J h β κ hJ hβ hk hp C c hC hc he
  · intro hs
    exact limit_relaxation_of_stability hd J h β κ hk hp 1 zero_lt_one (hs 1 zero_lt_one)

theorem graphical_relaxation_iff_stable (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (g : ℝ → ℝ) (hg : GraphicalCouplings d J h β g) :
    GapRelaxation g ↔ StableForAllBudgets d J h β κ := by
  rw [← limit_relaxation_iff_stable hd J h β κ hk hp hJ hβ]
  unfold GapRelaxation
  constructor <;> rintro ⟨C,c,hC,hc,he⟩ <;> refine ⟨C,c,hC,hc,fun t ht => ?_⟩
  · rw [uInfinity_identification hp hg t ht]
    exact he t ht
  · rw [← uInfinity_identification hp hg t ht]
    exact he t ht

end
end IsingStability.Stopped
