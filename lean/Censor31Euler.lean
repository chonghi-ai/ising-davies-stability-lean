import Censor31Word

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

theorem euler_apply (I : Finset (TorusSite d L)) (δ : ℝ) (f : Obs d L)
    (x : Spin (TorusSite d L)) :
    (1 + δ • part J h β I) f x = (1 - δ * I.card) * f x +
      δ * ∑ i ∈ I, refresh J h β i f x := by
  change f x + δ * part J h β I f x = _
  rw [part_apply,Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

theorem euler_pair (I : Finset (TorusSite d L)) (δ : ℝ) (u f : Obs d L) :
    pair J h β u ((1 + δ • part J h β I) f) = pair J h β u f +
      δ * ∑ i ∈ I, (pair J h β u (refresh J h β i f) - pair J h β u f) := by
  unfold pair
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := I), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [euler_apply, Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  ring

theorem euler_adj (hl : 3 ≤ L) (I : Finset (TorusSite d L)) (δ : ℝ) (u f : Obs d L) :
    pair J h β u ((1 + δ • part J h β I) f) = pair J h β ((1 + δ • part J h β I) u) f := by
  rw [pair_comm _ _ _ _ f,euler_pair,euler_pair]
  simp only [adjoint J h β hl _ u f,pair_comm J h β f u,pair_comm J h β f (refresh J h β _ u)]

theorem euler_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (I : Finset (TorusSite d L))
    {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ * I.card ≤ 1) {f : Obs d L} (hf : Monotone f) :
    Monotone ((1 + δ • part J h β I) f) := by
  intro x y hxy
  rw [euler_apply,euler_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf hxy) (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => refresh_mono J h β hJ hb i hf hxy) hδ)

theorem euler_order (hl : 3 ≤ L) {I S : Finset (TorusSite d L)}
    (hs : I ⊆ S) {δ : ℝ} (hδ : 0 ≤ δ)
    {u f : Obs d L} (hu : Monotone u) (hf : Monotone f) :
    pair J h β u ((1 + δ • part J h β S) f) ≤ pair J h β u ((1 + δ • part J h β I) f) := by
  rw [euler_pair,euler_pair]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hδ
  rw [← Finset.sum_sdiff hs]
  exact add_le_of_nonpos_left (Finset.sum_nonpos fun i _ =>
    sub_nonpos.mpr (single J h β hl i hu hf))

theorem pow_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (I : Finset (TorusSite d L))
    {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ * I.card ≤ 1) {f : Obs d L}
    (hf : Monotone f) (n : ℕ) : Monotone (((1+δ • part J h β I)^n) f) := by
  induction n with
  | zero => rw [pow_zero]; exact hf
  | succ n ih =>
    rw [pow_succ']
    exact euler_mono J h β hJ hb I hδ h₁ ih

theorem pow_order (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {I S : Finset (TorusSite d L)} (hs : I ⊆ S) {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ * S.card ≤ 1)
    {u f : Obs d L} (hu : Monotone u) (hf : Monotone f) (n : ℕ) :
    pair J h β u (((1+δ • part J h β S)^n) f) ≤ pair J h β u (((1+δ • part J h β I)^n) f) := by
  induction n generalizing u with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    have hi := le_trans (mul_le_mul_of_nonneg_left
      (show (I.card:ℝ) ≤ S.card by exact_mod_cast Finset.card_le_card hs) hδ) h₁
    rw [pow_succ',pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    refine (euler_order J h β hl hs hδ hu (pow_mono J h β hJ hb S hδ h₁ hf n)).trans ?_
    rw [euler_adj J h β hl I,euler_adj J h β hl I]
    exact ih (euler_mono J h β hJ hb I hδ hi hu)

end
end IsingStability.Stopped.Censor

