import Censor31Atom

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

theorem residual (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (a : A) {c : ℝ} (hc : c ≤ p a) (f : A → ℝ) {u v : ℝ}
    (hb : ∀ x, f x ∈ Set.Icc u v) :
    (∑ x, p x * f x) - c * f a ∈ Set.Icc ((1-c)*u) ((1-c)*v) := by
  let r x := p x - (if x = a then c else 0)
  have hr (x) : 0 ≤ r x := by
    by_cases he : x = a
    · subst x
      simpa [r] using sub_nonneg.mpr hc
    simpa only [r,ite_eq_right he,sub_zero] using hp x
  have ht : ∑ x, r x = 1-c := by simp [r,Finset.sum_sub_distrib,hs]
  have he : ∑ x, r x * f x = (∑ x, p x * f x) - c * f a := by
    simp [r,sub_mul,Finset.sum_sub_distrib]
  rw [← he,← ht,Finset.sum_mul,Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).1 (hr x),
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hr x)⟩

theorem contract (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (ht : ∑ x, q x = 1)
    (a : A) {c : ℝ} (hpc : c ≤ p a) (hqc : c ≤ q a)
    {f : A → ℝ} {B : ℝ} (hb : ∀ x y, f x - f y ≤ B) :
    (∑ x, p x * f x) - ∑ x, q x * f x ≤ (1-c)*B := by
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ f ⟨a,Finset.mem_univ a⟩
  have hw : ∀ x, f x ∈ Set.Icc (f y) (f y + B) :=
    fun x => ⟨hy x (Finset.mem_univ x),by linarith only [hb x y]⟩
  linarith only [(residual p hp hs a hpc f hw).2,(residual q hq ht a hqc f hw).1]

end
end IsingStability.Stopped.Censor

