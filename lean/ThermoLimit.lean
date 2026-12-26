import ComparisonLaw
import SpeedTail

/-!
# Fixed-time limits of the torus disagreements

The finite-pair estimate has a single factorial term. In particular,
taking the limit in one side costs no factor two. The limit is defined
without any appeal to a stochastic process on the infinite lattice.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def PairComparison (d : ℕ) (J h β : ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (R : ℕ), 1 ≤ R → ∀ (b c : ℕ)
    (hb : 2*R+3 ≤ b) (hc : 2*R+3 ≤ c),
    |uTorus d b (by omega) J h β t - uTorus d c (by omega) J h β t| ≤
      (2*(d:ℝ)*t)^R / (R.factorial:ℝ)

/-- Only the tail at sides at least three enters the limit. -/
def sideGap (d : ℕ) (J h β t : ℝ) (b : ℕ) : ℝ :=
  if hb : 3 ≤ b then uTorus d b hb J h β t else 0

def uInfinity (d : ℕ) (J h β t : ℝ) : ℝ :=
  limUnder atTop (sideGap d J h β t)

theorem sideGap_eq (d : ℕ) (J h β t : ℝ) (b : ℕ) (hb : 3 ≤ b) :
    sideGap d J h β t b = uTorus d b hb J h β t := by simp [sideGap, hb]

theorem speedTerm_tendsto_zero (d : ℕ) (t : ℝ) :
    Tendsto (fun R => speedTerm d R t) atTop (𝓝 0) :=
  (speedTerm_hasSum d t).summable.tendsto_atTop_zero

theorem uInfinity_zero (d : ℕ) (J h β : ℝ) : uInfinity d J h β 0 = 1 := by
  have hlim : Tendsto (sideGap d J h β 0) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
    rw [sideGap_eq d J h β _ b hb, uTorus_zero]
  exact hlim.limUnder_eq

variable {d : ℕ} {J h β : ℝ} (hp : PairComparison d J h β)
include hp

theorem sideGap_compare (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b c : ℕ) (hb : 2*R+3 ≤ b) (hc : 2*R+3 ≤ c) :
    |sideGap d J h β t b - sideGap d J h β t c| ≤ speedTerm d R t := by
  rw [sideGap_eq _ _ _ _ _ b (by omega), sideGap_eq _ _ _ _ _ c (by omega)]
  simpa only [speedTerm, Nat.cast_mul, Nat.cast_ofNat] using hp t ht R hR b c hb hc

theorem sideGap_cauchy (t : ℝ) (ht : 0 ≤ t) : CauchySeq (sideGap d J h β t) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨R,hR,hεR⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((speedTerm_tendsto_zero d t).eventually (gt_mem_nhds hε))).exists
  refine ⟨2*R+3,fun b hb c hc => ?_⟩
  rw [Real.dist_eq]
  exact (sideGap_compare hp t ht R hR b c hb hc).trans_lt hεR

theorem sideGap_tendsto (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (sideGap d J h β t) atTop (𝓝 (uInfinity d J h β t)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (sideGap_cauchy hp t ht)
  rw [uInfinity, hx.limUnder_eq]
  exact hx

theorem uInfinity_mem (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    uInfinity d J h β t ∈ Set.Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto (sideGap_tendsto hp t ht)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
  rw [sideGap_eq _ _ _ _ _ b hb]
  exact uTorus_mem _ _ hb _ _ _ _ hJ hβ ht

theorem uInfinity_bound (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - uInfinity d J h β t| ≤ speedTerm d R t := by
  rw [← sideGap_eq]
  apply le_of_tendsto (tendsto_const_nhds.sub (sideGap_tendsto hp t ht)).abs
  filter_upwards [eventually_ge_atTop (2*R+3)] with c hc
  exact sideGap_compare hp t ht R hR b c hb hc

theorem uInfinity_theta (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b : ℕ) (hb : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - uInfinity d J h β t| ≤ speedTheta d R t :=
  (uInfinity_bound hp t ht R hR b hb).trans (speedTerm_le_theta d R t ht)

end
end IsingStability.Stopped
