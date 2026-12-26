import Geo30Direct

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L a n p u k : ℕ}

def firstLog (u : ℕ) := 6 + Nat.log2 u
def block (u : ℕ) := firstLog u + 2 + Nat.log2 (firstLog u)

/-- At n ≥ border d a the polynomial in the cut error is dominated by its geometric tail. -/
def border (d a : ℕ) := (4*d+1) * block (a*(4*d+1))

def explicit (d a : ℕ) := max 256 ((8*(border d a*a))^2)

theorem log_lower (u : ℕ) : 32*u ≤ 2^(firstLog u) := by
  apply le_trans (Nat.mul_le_mul_left 32 (Nat.lt_log2_self (n := u)).le)
  rw [firstLog,pow_succ,pow_add]
  norm_num
  omega

theorem log_smaller (hk : 6 ≤ k) : k.log2 + 3 ≤ k := by
  have ht : k < 2^(k-2) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k+1-2 = (k-2)+1 by omega,pow_succ]
      omega
  have := (Nat.log2_lt (show k ≠ 0 by omega)).mpr ht
  omega

theorem start (u : ℕ) : 32*u*(block u+1) ≤ 2^(block u) := by
  have he : block u+1 ≤ 2*firstLog u := by
    have := log_smaller (show 6 ≤ firstLog u by unfold firstLog; omega)
    unfold block
    omega
  have hu := Nat.lt_log2_self (n := firstLog u)
  have hv : 2*firstLog u ≤ 2^(2+(firstLog u).log2) := by
    rw [pow_add]
    rw [pow_succ] at hu
    norm_num
    omega
  conv_rhs => rw [block,add_assoc,pow_add]
  exact Nat.mul_le_mul (log_lower u) (he.trans hv)

theorem later (hk : block u ≤ k) : 32*u*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => exact start u
  | succ k _ ih =>
    rw [pow_succ]
    exact (Nat.mul_le_mul_left (32*u) (by omega : k+1+1 ≤ 2*(k+1))).trans (by
      rw [mul_left_comm]
      rwa [mul_comm (2^k),Nat.mul_le_mul_left_iff (show 0 < 2 by decide)])

theorem tail (hd : 0 < d) (hn : border d a ≤ n) :
    9*(16*a*n)^(4*d+1) ≤ 2^n := by
  let p := 4*d+1
  have hp : 0 < p := by unfold p; omega
  have h9 : 9 ≤ 2^p := le_trans (by decide : 9 ≤ (2:ℕ)^4) (Nat.pow_le_pow_right (by decide)
    (show 4 ≤ p by unfold p; omega))
  have hq : block (a*p) ≤ n/p := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
  have hx : n ≤ p*(n/p+1) := by
    have hz := Nat.div_add_mod n p
    have hr := Nat.mod_lt n hp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hy : 2*(16*a*n) ≤ 2^(n/p) := by
    apply le_trans _ (later hq)
    convert Nat.mul_le_mul_left (32*a) hx using 1 <;> ring
  apply le_trans (Nat.mul_le_mul_right _ h9)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hy p).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))

theorem explicit_small (hd : 0 < d) (ha : 0 < a) (m : ℕ) (hm : explicit d a ≤ m)
    (u : ℕ) (hu : u ≤ m^d) :
    Real.exp ((u:ℝ)^2/(4*(1/6:ℝ)^2)*(1/2)^(width m / a))-1 ≤ 1/(m.sqrt:ℝ) := by
  have hn := nscale ha ((le_max_right _ _).trans hm)
  have h0 : 256 ≤ m := (le_max_left _ _).trans hm
  have hk : 0 < m.sqrt := Nat.sqrt_pos.mpr (by omega)
  apply tiny (by positivity) (by positivity)
  have hv : 0 < border d a := by
    unfold border block
    positivity
  let N := width m / a
  have hw := polynomial ha (show 1 ≤ width m/a from hv.trans_le hn) hu
  have ht : (9:ℝ)*(((16*a:ℕ):ℝ)*(N:ℝ))^(4*d+1) ≤ (2:ℝ)^N := by
    exact_mod_cast (tail hd hn)
  have hh := (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 9)).trans ht
  rw [show (1/2:ℝ)^N = 1/2^N by rw [div_pow,one_pow]]
  convert (div_le_one (by positivity : 0 < (2:ℝ)^N)).mpr hh using 1
  ring

theorem direct_explicit (hd : 0 < d) (ha : 0 < a)
    {Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}
    (hn : ∀ I A W, Test I A W → ∀ x, 0 ≤ W x) {b : ℝ} (hb : 0 < b)
    (ht : ∀ I : Finset (TorusSite d L), I.card ≤ (explicit d a)^d → P Test I b)
    (hs : Direct a Test) (I : Finset (TorusSite d L)) :
    P Test I (b * Real.exp ((d:ℝ)*(28/Real.sqrt (explicit d a)))) :=
  mono hn (cost_high _ hb (fun _ : Fin d => L))
    (boxes hd (le_max_left _ _) (explicit_small hd ha) hb hn ht (direct_step hs) _ I (full I))

theorem direct_bound (hd : 0 < d) (ha : 0 < a)
    (base : ℕ → ℝ) (hb : ∀ n, 0 < base n) :
    ∀ L : ℕ, 3 ≤ L →
      ∀ Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop,
      (∀ I A W, Test I A W → ∀ x, 0 ≤ W x) →
      (∀ I n, I.card ≤ n → P Test I (base n)) →
      Direct a Test → ∀ I, P Test I
        (base ((explicit d a)^d) * Real.exp ((d:ℝ)*(28/Real.sqrt (explicit d a)))) :=
  fun _ _ _ hn ht hs => direct_explicit hd ha hn (hb _) (fun I => ht I _) hs

end
end IsingStability.Stopped.Geo
