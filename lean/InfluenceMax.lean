import InfluenceScalar

/-!
# The exact finite influence coefficient

The list contains every adjacent increment as the number of plus neighbours
runs from zero to twice the dimension. In dimension zero the empty family
of increments has the declared bound zero.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def plusProbCount (d : ℕ) (J h β : ℝ) (n : ℕ) : ℝ :=
  isingProb β (J * (2 * (n:ℝ) - 2 * (d:ℝ)) + h)

def influenceStep (d : ℕ) (J h β : ℝ) (n : ℕ) : ℝ :=
  plusProbCount d J h β (n+1) - plusProbCount d J h β n

def influenceValues (d : ℕ) (J h β : ℝ) : Finset ℝ :=
  insert 0 ((Finset.range (2*d)).image (influenceStep d J h β))

def influenceMax (d : ℕ) (J h β : ℝ) : ℝ :=
  (influenceValues d J h β).max' (by simp [influenceValues])

theorem influenceStep_eq (d : ℕ) (J h β : ℝ) (n : ℕ) :
    influenceStep d J h β n =
      fieldJump (β*J) (β * J * (2 * (n:ℝ) - 2 * (d:ℝ) + 1) + β*h) := by
  simp only [influenceStep, plusProbCount, isingProb_tanh, fieldJump, Nat.cast_add,
    Nat.cast_one]
  ring_nf

theorem influenceStep_nonneg (d : ℕ) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (n : ℕ) :
    0 ≤ influenceStep d J h β n := by
  unfold influenceStep plusProbCount
  apply sub_nonneg.mpr
  apply isingProb_mono hβ
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by push_cast; linarith) hJ) _

theorem influenceMax_nonneg (d : ℕ) (J h β : ℝ) : 0 ≤ influenceMax d J h β :=
  Finset.le_max' _ 0 (by simp [influenceValues])

theorem influenceStep_le {d n : ℕ} (hn : n < 2*d) (J h β : ℝ) :
    influenceStep d J h β n ≤ influenceMax d J h β := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))

theorem influenceMax_bound (d : ℕ) (J h β a : ℝ) (ha : 0 ≤ a)
    (hm : ∀ n, n < 2*d → influenceStep d J h β n ≤ a) :
    influenceMax d J h β ≤ a := by
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact ha
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
  exact hm n (Finset.mem_range.mp hn)

theorem influenceMax_attained {d : ℕ} (hd : 1 ≤ d) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    ∃ n, n < 2*d ∧ influenceStep d J h β n = influenceMax d J h β := by
  have hv : influenceMax d J h β ∈ influenceValues d J h β :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hv with hz | hm
  · exact ⟨0, by omega, le_antisymm (influenceStep_le (by omega) J h β)
      (hz ▸ influenceStep_nonneg d J h β hJ hβ 0)⟩
  obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hm
  exact ⟨n, Finset.mem_range.mp hn, he⟩

theorem influenceMax_le (d : ℕ) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    influenceMax d J h β ≤ Real.tanh (β*J) := by
  apply influenceMax_bound _ _ _ _ _ (influence_tanh_nonneg (mul_nonneg hβ hJ))
  intro n _
  rw [influenceStep_eq, ← fieldJump_center]
  exact fieldJump_antitone (mul_nonneg hβ hJ) (by rw [abs_zero]; exact abs_nonneg _)

theorem odd_field_abs (d n : ℕ) (c : ℝ) :
    |c| ≤ |c * (2 * (n:ℝ) - 2 * (d:ℝ) + 1)| := by
  rw [abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  rcases lt_or_ge n d with h | h
  · have hn : (n:ℝ) + 1 ≤ d := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have hn : (d:ℝ) ≤ n := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

theorem influenceMax_zero {d : ℕ} (hd : 1 ≤ d) (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    influenceMax d J 0 β = Real.tanh (2*β*J)/2 := by
  rw [mul_assoc, ← fieldJump_next]
  apply le_antisymm
  · apply influenceMax_bound
    · rw [fieldJump_next]
      exact div_nonneg (influence_tanh_nonneg (by positivity)) (by norm_num)
    intro n _
    rw [influenceStep_eq, mul_zero, add_zero]
    exact fieldJump_antitone (mul_nonneg hβ hJ) (odd_field_abs d n _)
  · have hh := influenceStep_le (show d < 2*d by omega) J 0 β
    rw [influenceStep_eq, sub_self, zero_add, mul_one, mul_zero, add_zero] at hh
    exact hh

theorem plusProbCount_le {d m n : ℕ} (J h β : ℝ) (hmn : m ≤ n) (hn : n ≤ 2*d) :
    plusProbCount d J h β n - plusProbCount d J h β m ≤
      influenceMax d J h β * ((n:ℝ) - (m:ℝ)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hh := influenceStep_le (show n < 2*d by omega) J h β
    unfold influenceStep at hh
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

theorem plusProbCount_abs {d m n : ℕ} (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hm : m ≤ 2*d) (hn : n ≤ 2*d) :
    |plusProbCount d J h β m - plusProbCount d J h β n| ≤
      influenceMax d J h β * |(m:ℝ) - (n:ℝ)| := by
  wlog hw : n ≤ m generalizing n m
  · rw [abs_sub_comm, abs_sub_comm (m:ℝ)]
    exact this hn hm (by omega)
  have hw' : (n:ℝ) ≤ m := by exact_mod_cast hw
  have hp : plusProbCount d J h β n ≤ plusProbCount d J h β m :=
    isingProb_mono hβ (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hJ) _)
  rw [abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg (sub_nonneg.mpr hw')]
  exact plusProbCount_le J h β hw hm

end
end IsingStability.Stopped

