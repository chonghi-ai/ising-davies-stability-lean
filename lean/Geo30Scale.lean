import Geo30Plan

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

open Filter Topology
variable {m n a d u : ℕ} {p : ℝ}

theorem nscale (ha : 0 < a) (hm : (8*(n*a))^2 ≤ m) : n ≤ width m / a := by
  have hl : 8*(n*a) ≤ m.sqrt := Nat.le_sqrt.mpr (by rwa [sq] at hm)
  unfold width
  exact (Nat.le_div_iff_mul_le ha).mpr (by omega)

theorem scale_lt (ha : 0 < a) (hn : 1 ≤ width m / a) :
    m.sqrt + 1 ≤ 16 * a * (width m / a) := by
  have hm := Nat.mod_add_div (width m) a
  have hu := Nat.mod_lt (width m) ha
  have hl := Nat.mul_le_mul_left a hn
  rw [mul_assoc 16 a _]
  unfold width at *
  omega

theorem polynomial (ha : 0 < a) (hn : 1 ≤ width m / a) (hu : u ≤ m ^ d) :
    (u:ℝ)^2 * ((m.sqrt : ℝ)+1) ≤ (((16*a : ℕ) : ℝ) * ((width m / a : ℕ) : ℝ)) ^ (4*d+1) := by
  have h1 := scale_lt ha hn
  let b := 16*a*(width m/a)
  have hl : m ≤ b^2 := (Nat.lt_succ_sqrt m).le.trans (by rw [sq]; exact Nat.mul_le_mul h1 h1)
  have hx : u^2 * (m.sqrt + 1) ≤ b^(4*d+1) := by
    have hy := Nat.pow_le_pow_left (hu.trans (Nat.pow_le_pow_left hl d)) 2
    apply le_trans (Nat.mul_le_mul hy h1)
    rw [← pow_mul,← pow_mul,← pow_succ]
    exact le_of_eq (by congr 1; ring)
  dsimp [b] at hx
  exact_mod_cast hx

theorem tiny {x k : ℝ} (hk : 0 < k) (hn : 0 ≤ x) (hh : x*(k+1) ≤ 1) :
    Real.exp x - 1 ≤ 1/k := by
  have hp : x < 1 := by
    by_contra! hu
    nlinarith
  rw [sub_le_iff_le_add]
  refine (Real.exp_bound_div_one_sub_of_interval hn hp).trans ?_
  have ht : 0 < 1-x := by linarith
  field_simp
  nlinarith

theorem cutoff (d : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∃ M : ℕ, 256 ≤ M ∧ ∀ m ≥ M, ∀ u : ℕ, u ≤ m^d →
      Real.exp ((u:ℝ)^2/(4*p^2)*(1/2)^(width m / a))-1 ≤ 1/(m.sqrt:ℝ) := by
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (4*d+1)
    (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  have ht := hlim.const_mul (((16*a : ℕ) : ℝ)^(4*d+1))
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by positivity : 0 < 4*p^2)))
  refine ⟨max 256 ((8*((N+1)*a))^2),le_max_left _ _,?_⟩
  intro m hm u hu
  have hn := nscale ha ((le_max_right _ _).trans hm)
  have h0 : 256 ≤ m := (le_max_left _ _).trans hm
  have hk : 0 < m.sqrt := Nat.sqrt_pos.mpr (by omega)
  apply tiny (by positivity) (by positivity)
  have hv := polynomial ha (show 1 ≤ width m/a by omega) hu
  have he := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (1/2:ℝ)^(width m/a))
  have hs := hN (width m/a) (by omega)
  rw [mul_pow] at he
  rw [← mul_assoc] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*p^2)
  rw [one_mul]
  convert he.trans hs.le using 1
  field_simp

end
end IsingStability.Stopped.Geo
