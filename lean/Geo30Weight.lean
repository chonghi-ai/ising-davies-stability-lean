import Geo30Plan

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {M m : ℕ}

def size (M m : ℕ) := Real.sqrt (max (3*(M:ℝ)/4) (m:ℝ))

def weight (M m : ℕ) := 28/Real.sqrt M - 24/size M m

theorem pos_size (hM : 0 < M) (m : ℕ) : 0 < size M m :=
  Real.sqrt_pos_of_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))

theorem weight_low (hM : 0 < M) (m : ℕ) : 0 ≤ weight M m := by
  unfold weight
  have hs := pos_size hM m
  have hu : 0 < Real.sqrt M := by positivity
  have hq : 3*(M:ℝ)/4 ≤ (size M m)^2 := by
    unfold size
    rw [Real.sq_sqrt (by positivity)]
    exact le_max_left _ _
  rw [sub_nonneg,div_le_div_iff₀ hs hu]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ M by positivity)]

theorem weight_hi (M m : ℕ) : weight M m ≤ 28/Real.sqrt M :=
  sub_le_self _ (div_nonneg (by norm_num) (Real.sqrt_nonneg _))

theorem major (hM : 0 < M) (hm : M ≤ m) : size M m = Real.sqrt m := by
  have he : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0:ℝ) < M := by exact_mod_cast hM
  unfold size
  rw [max_eq_right (by linarith)]

theorem size_drop (hM : 0 < M) (hm : M ≤ m) : 8 * size M (3*m/4) ≤ 7 * size M m := by
  have hv : ((3*m/4:ℕ):ℝ) ≤ 3*(m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (3*m) 4
  have hu : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hq : (size M (3*m/4))^2 ≤ 3*(m:ℝ)/4 := by
    unfold size
    rw [Real.sq_sqrt (by positivity)]
    exact max_le (by linarith) hv
  rw [major hM hm]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ m by positivity), Real.sqrt_nonneg (m:ℝ)]

theorem weight_drop (hM : 256 ≤ M) (hm : M ≤ m) :
    3/(m.sqrt:ℝ) + weight M (3*m/4) ≤ weight M m := by
  have h0 : 0 < M := by omega
  have hu : 0 < (m.sqrt:ℝ) := by
    exact_mod_cast Nat.sqrt_pos.mpr (show 0 < m by omega)
  have ht := pos_size h0 m
  have hv := pos_size h0 (3*m/4)
  have hq := size_drop h0 hm
  have h1 : 7 ≤ (m.sqrt:ℝ) := by
    exact_mod_cast Nat.le_sqrt.mpr (show 7*7 ≤ m by omega)
  have h2 : size M m ≤ (m.sqrt:ℝ) + 1 := by
    rw [major h0 hm,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show m ≤ (m.sqrt+1)^2 from by rw [sq]; exact (Nat.lt_succ_sqrt m).le)
  have h3 : size M (3*m/4) ≤ (m.sqrt:ℝ) := by linarith
  unfold weight
  suffices h : 3/(m.sqrt:ℝ) ≤ 24/size M (3*m/4) - 24/size M m by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h3 ht.le,mul_le_mul_of_nonneg_left hq hu.le]

end
end IsingStability.Stopped.Geo
