import SpeedTail

/-!
# Pascal bounds for ordered update paths

In forward order the writes are to vertices 1 through ℓ. In reverse
order they are to vertices 0 through ℓ-1. The final neighbour in the
latter case needs no write, so the event does not require one union
term per terminal vertex.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def routeCount (D : ℕ) (rev : Bool) (ℓ : ℕ) : ℕ :=
  D ^ (if rev then ℓ - 1 else ℓ)

def speedBin (D : ℕ) (rev : Bool) (n ℓ : ℕ) (δ : ℝ) : ℝ :=
  (routeCount D rev ℓ : ℝ) * (n.choose ℓ : ℝ) * δ^ℓ

theorem speedBin_nonneg (D : ℕ) (rev : Bool) (n ℓ : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ speedBin D rev n ℓ δ := by
  unfold speedBin
  positivity

theorem speedBin_zero (D : ℕ) (rev : Bool) (n : ℕ) (δ : ℝ) :
    speedBin D rev n 0 δ = 1 := by
  simp [speedBin, routeCount]

theorem speedBin_eq_zero_of_lt (D : ℕ) (rev : Bool) (n ℓ : ℕ) (δ : ℝ) (hn : n < ℓ) :
    speedBin D rev n ℓ δ = 0 := by
  simp [speedBin, Nat.choose_eq_zero_of_lt hn]

theorem routeCount_step (D : ℕ) (rev : Bool) (ℓ : ℕ) (h : rev = true → ℓ ≠ 0) :
    routeCount D rev (ℓ+1) = routeCount D rev ℓ * D := by
  cases rev with
  | false => exact pow_succ _ _
  | true =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h rfl)
    exact pow_succ _ _

theorem speedBin_step (D : ℕ) (rev : Bool) (n ℓ : ℕ) (δ : ℝ) (h : rev = true → ℓ ≠ 0) :
    speedBin D rev (n+1) (ℓ+1) δ =
      speedBin D rev n (ℓ+1) δ + (D:ℝ) * (δ * speedBin D rev n ℓ δ) := by
  unfold speedBin
  rw [Nat.choose_succ_succ, Nat.cast_add, routeCount_step D rev ℓ h, Nat.cast_mul, pow_succ]
  ring

theorem speedBin_one_back (D n : ℕ) (δ : ℝ) :
    speedBin D true (n+1) 1 δ = speedBin D true n 1 δ + δ := by
  simp [speedBin, routeCount, add_mul]

theorem speedBin_back_mul (D n ℓ : ℕ) (δ : ℝ) :
    speedBin D true n (ℓ+1) δ * D = speedBin D false n (ℓ+1) δ := by
  unfold speedBin
  rw [show routeCount D true (ℓ+1) = D^ℓ from rfl,
    show routeCount D false (ℓ+1) = D^(ℓ+1) from rfl, Nat.cast_pow, Nat.cast_pow, pow_succ]
  ring

theorem speedBin_le_forward (D : ℕ) (rev : Bool) (n ℓ : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hD : 0 < D) :
    speedBin D rev n ℓ δ ≤ speedBin D false n ℓ δ := by
  have hr : routeCount D rev ℓ ≤ routeCount D false ℓ := by
    cases rev with
    | true => exact Nat.pow_le_pow_right hD (Nat.sub_le ℓ 1)
    | false => exact le_rfl
  unfold speedBin
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)) (pow_nonneg hδ _)

theorem speedBin_le_term (d : ℕ) (rev : Bool) (n ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T) (hd : 0 < d) :
    speedBin (2*d) rev n ℓ (T/n) ≤ speedTerm d ℓ T := by
  refine (speedBin_le_forward _ _ _ _ _ (by positivity) (by positivity)).trans ?_
  have ht : (n:ℝ) * (T/n) ≤ T := by
    by_cases hn : n = 0
    · simpa [hn] using hT
    · exact le_of_eq (mul_div_cancel₀ T (by exact_mod_cast hn))
  have hb := mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) ℓ n)
    (show 0 ≤ (T/n)^ℓ by positivity)
  rw [div_mul_eq_mul_div, ← mul_pow] at hb
  have hstep := hb.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ht ℓ) (Nat.cast_nonneg _))
  unfold speedBin speedTerm
  rw [mul_assoc, mul_pow, mul_div_assoc, show routeCount (2*d) false ℓ = (2*d)^ℓ from rfl,
    Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

theorem speedBin_back_le (d n ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T) (hd : 0 < d) :
    speedBin (2*d) true n (ℓ+1) (T/n) ≤ speedTerm d (ℓ+1) T / (↑(2*d) : ℝ) := by
  rw [le_div_iff₀ (by positivity), speedBin_back_mul]
  exact speedBin_le_term d false n (ℓ+1) T hT hd

end
end IsingStability.Stopped
