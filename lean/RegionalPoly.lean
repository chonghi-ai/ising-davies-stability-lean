import RegionalComparison

/-! # Uniform budgets for arbitrary families of finite regions -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

def regionLog (n : ℕ) := Real.log (Real.exp 1 * (max 1 (n : ℝ)))

theorem regionLog_ge_one (n : ℕ) : 1 ≤ regionLog n := by
  unfold regionLog
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  exact le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))

theorem regionLog_of_pos (n : ℕ) (hn : 0 < n) :
    regionLog n = Real.log (Real.exp 1 * n) := by
  rw [regionLog,max_eq_right (show (1:ℝ) ≤ n by exact_mod_cast hn)]

theorem logDelay_uniform (B c : ℝ) (n : ℕ) (hc : 0 < c) (hb : B ≤ 3*(n:ℝ)) :
    logDelay B c ≤ ((Real.log 12 + 1) / c) * regionLog n := by
  have h1 := regionLog_ge_one n
  have hn : 1 ≤ max 1 (n:ℝ) := le_max_left _ _
  have hu : max 1 (4*B) ≤ 12 * max 1 (n:ℝ) :=
    max_le (by linarith) (by linarith [le_max_right 1 (n:ℝ)])
  have h2 := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity)] at h2
  have h3 : Real.log (max 1 (n:ℝ)) ≤ regionLog n := by
    unfold regionLog
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    linarith
  rw [logDelay,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 12)]) hc.le

abbrev RegionClass (d : ℕ) := (L : ℕ) → Finset (TorusSite d L) → Prop

def RegionPoly {d : ℕ} (F : RegionClass d)
    (T : ∀ L : ℕ, Finset (TorusSite d L) → ℝ) : Prop :=
  ∃ a q : ℝ, 0 < a ∧ 0 < q ∧ ∀ L : ℕ, 3 ≤ L → ∀ A, F L A →
    T L A ≤ a * regionLog A.card ^ q

variable {d : ℕ} (F : RegionClass d) (J h β κ : ℝ)

def FrozenPoly := RegionPoly F (fun _ A => frozenQuarter J h β A)
def QuantumPoly := RegionPoly F (fun _ A => regionHalf J h β κ A)
def StrictQuantumPoly := RegionPoly F (fun _ A => strictHalfTime (regionD J h β κ A))

theorem frozenPoly_iff :
    FrozenPoly F J h β ↔ ∃ a q : ℝ, 0 < a ∧ 0 < q ∧ ∀ L : ℕ, 3 ≤ L → ∀ A, F L A →
      ∀ τ x, frozenTV J h β (activeSites A) τ (a * regionLog A.card ^ q) x ≤ 1/4 := by
  constructor
  · rintro ⟨a,q,ha,hq,hp⟩
    exact ⟨a,q,ha,hq,fun L hl A hA => (frozenWorst_le_iff _ _ _ _ _ _).mp
      ((frozenQuarter_le J h β A hl _).mp (hp L hl A hA)).2⟩
  rintro ⟨a,q,ha,hq,hp⟩
  refine ⟨a,q,ha,hq,fun L hl A hA => (frozenQuarter_le J h β A hl _).mpr
    ⟨?_,frozenWorst_le _ _ _ _ _ _ (hp L hl A hA)⟩⟩
  exact mul_nonneg ha.le (Real.rpow_nonneg (zero_le_one.trans (regionLog_ge_one _)) _)

variable (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
include hJ hb hk

theorem regional_strict_iff : StrictQuantumPoly F J h β κ ↔ QuantumPoly F J h β κ := by
  constructor
  · rintro ⟨a,q,ha,hq,hp⟩
    exact ⟨a,q,ha,hq,fun L hl A hA =>
      (strict_region_sandwich J h β κ A hl hJ hb hk).1.trans (hp L hl A hA)⟩
  rintro ⟨a,q,ha,hq,hp⟩
  refine ⟨2*a,q,by positivity,hq,fun L hl A hA => ?_⟩
  rw [mul_assoc]
  exact (strict_region_sandwich J h β κ A hl hJ hb hk).2.trans
    (mul_le_mul_of_nonneg_left (hp L hl A hA) (by norm_num))

end
end IsingStability.Stopped

