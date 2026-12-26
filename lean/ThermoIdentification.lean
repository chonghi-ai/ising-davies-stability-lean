import ThermoLimit

/-!
# Identification test for a separate graphical construction

The only part of a coupling needed here is its pushforward to the
three indicators of finite disagreement, infinite disagreement and
exceptional dependence on the exterior. The pushforward has eight
atoms even when the original probability space is infinite.
Existence of the marked process and validity of these particular
joint laws are separate mathematical obligations.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

abbrev GapAtom := Bool × Bool × Bool

def gapMass (p : GapAtom → ℝ) (f : GapAtom → Bool) : ℝ :=
  ∑ a, if f a then p a else 0

/-- The first two indicators agree off the third event, almost surely. -/
def GapCoupling (x y δ : ℝ) : Prop :=
  ∃ p : GapAtom → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    gapMass p (fun a => a.1) = x ∧ gapMass p (fun a => a.2.1) = y ∧
    gapMass p (fun a => a.2.2) ≤ δ ∧
    ∀ a, a.2.2 = false → a.1 ≠ a.2.1 → p a = 0

theorem gapCoupling_error {x y δ : ℝ} (h : GapCoupling x y δ) : |x - y| ≤ δ := by
  obtain ⟨p,hp,_,rfl,rfl,hb,he⟩ := h
  unfold gapMass at *
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hb)
  apply Finset.sum_le_sum
  rintro ⟨i,j,k⟩ _
  have h := hp (i,j,k)
  have hv := he (i,j,k)
  cases i <;> cases j <;> cases k <;> simp_all
  all_goals exact (abs_of_nonneg h).le

/-- For each radius, use just one side. This is a condition on a
candidate function supplied by an independent construction. -/
def GraphicalCouplings (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (R : ℕ), 1 ≤ R →
    GapCoupling (uTorus d (2*R+3) (by omega) J h β t) (g t) (speedTheta d R t)

theorem sideGap_diagonal_limit {d : ℕ} {J h β : ℝ} {g : ℝ → ℝ}
    (hg : GraphicalCouplings d J h β g) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun R => sideGap d J h β t (2*R+3)) atTop (𝓝 (g t)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (speedTheta_tendsto_zero d t).eventually (gt_mem_nhds hε)] with R hR he
  rw [Real.dist_eq, sideGap_eq _ _ _ _ _ _ (by omega)]
  exact (gapCoupling_error (hg t ht R hR)).trans_lt he

theorem uInfinity_identification {d : ℕ} {J h β : ℝ} {g : ℝ → ℝ}
    (hp : PairComparison d J h β) (hg : GraphicalCouplings d J h β g)
    (t : ℝ) (ht : 0 ≤ t) : uInfinity d J h β t = g t := by
  have hs : Tendsto (fun R : ℕ => 2*R+3) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with R hR
    omega
  exact tendsto_nhds_unique ((sideGap_tendsto hp t ht).comp hs) (sideGap_diagonal_limit hg t ht)

theorem graphical_fixed_time {d : ℕ} {J h β : ℝ} {g : ℝ → ℝ}
    (hp : PairComparison d J h β) (hg : GraphicalCouplings d J h β g)
    (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R) (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - g t| ≤ speedTerm d R t := by
  rw [← uInfinity_identification hp hg t ht]
  exact uInfinity_bound hp t ht R hR b hb

end
end IsingStability.Stopped
