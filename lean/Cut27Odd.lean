import Cut27Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {V L : Type} [DecidableEq V] (p q : L → V)

def hits (a b i : V) : ℕ := (if a = i then 1 else 0) + (if b = i then 1 else 0)

def incidences (A : Finset L) (i : V) : ℕ := ∑ e ∈ A, hits (p e) (q e) i

theorem pair_pow (a b i : V) (x : Spin V) :
    spinSign (x i) ^ hits a b i =
      (if a = i then spinSign (x i) else 1) * (if b = i then spinSign (x i) else 1) := by
  rw [hits,pow_add]
  split_ifs <;> simp

theorem degree_flip (A : Finset L) (i : V) :
    char p q A (fun j => if j = i then false else true) = (-1 : ℝ) ^ incidences p q A i := by
  rw [incidences,←Finset.prod_pow_eq_pow_sum,char]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [hits,pow_add]
  split_ifs <;> norm_num [spinSign]

variable [Fintype V]

theorem pair_prod (a b : V) (x : Spin V) :
    (∏ i, spinSign (x i) ^ hits a b i) = spinSign (x a) * spinSign (x b) := by
  simp only [pair_pow,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,↓reduceIte]

theorem degree_prod (A : Finset L) (x : Spin V) :
    char p q A x = ∏ i, spinSign (x i) ^ incidences p q A i := by
  simp only [incidences,←Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp only [pair_prod,char]

/-- Every label counts both endpoints, also for loops or parallel bonds. -/
theorem sources_iff (A : Finset L) (a b : V) :
    Sources p q A a b ↔ ∀ i, incidences p q A i % 2 = hits a b i % 2 := by
  constructor
  · intro h i
    have he := h (fun j => if j = i then false else true)
    rw [degree_flip] at he
    have hu : (-1:ℝ) ^ incidences p q A i = (-1:ℝ) ^ hits a b i := by
      rw [he,hits,pow_add]
      split_ifs <;> norm_num [spinSign]
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (hits a b i)] at hu
    have h₁ := Nat.mod_lt (incidences p q A i) (by decide : 0 < 2)
    have h₂ := Nat.mod_lt (hits a b i) (by decide : 0 < 2)
    have h3 : incidences p q A i % 2 = 0 ∨ incidences p q A i % 2 = 1 := by omega
    have h4 : hits a b i % 2 = 0 ∨ hits a b i % 2 = 1 := by omega
    rcases h3 with h|h <;> rcases h4 with g|g <;> norm_num [h,g] at hu <;> omega
  intro h x
  rw [degree_prod,←pair_prod a b x]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases (sign_at i).1 x with hx|hx
  · simp [hx]
  change spinSign (x i) = -1 at hx
  rw [hx,neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (hits a b i),h]

end
end IsingStability.Stopped.Susc.Free.SL
