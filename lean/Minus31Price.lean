import Sharp29Base

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

theorem price {n d N k : ℕ} {b h : ℝ} (hn : N^2 ≤ n) (hp : 0 < N)
    (hk : k * N ≤ 2*d*n) (hb : 1 ≤ b) (hh : 0 ≤ h) (hg : 2*(d:ℝ)*Real.log b ≤ h*N) :
    Real.exp (-2*h*n) * b^k ≤ Real.exp (-h*N^2) := by
  have h1 : 0 < b := zero_lt_one.trans_le hb
  have hu : (k:ℝ)*N ≤ 2*d*n := by exact_mod_cast hk
  have hv : (k:ℝ) * Real.log b ≤ h*n := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
    linarith only [mul_le_mul_of_nonneg_right hu (Real.log_nonneg hb),
      mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [← Real.exp_log h1,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have hw : (N:ℝ)^2 ≤ n := by exact_mod_cast hn
  linarith only [hv,mul_le_mul_of_nonneg_left hw hh]

theorem cover {X T : Type} [DecidableEq X] (A : Finset X) (I : Finset T) (B : T → Finset X)
    (f : X → ℝ) (hp : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ A, ∃ i ∈ I, x ∈ B i)
    {r : ℝ} (hr : ∀ i ∈ I, ∑ y ∈ B i, f y ≤ r) :
    ∑ x ∈ A, f x ≤ (I.card:ℝ)*r := by
  classical
  let F (x : X) (i : T) := if x ∈ B i then f x else 0
  have h1 : ∑ x ∈ A, f x ≤ ∑ x ∈ A, ∑ i ∈ I, F x i := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨i,hi,hix⟩ := hc x hx
    rw [show f x = F x i from (ite_eq_left hix).symm]
    exact Finset.single_le_sum (fun j _ => by unfold F; split <;> simp [hp]) hi
  rw [Finset.sum_comm] at h1
  apply h1.trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  unfold F
  rw [← Finset.sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (show A.filter (· ∈ B i) ⊆ B i from fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun x _ _ => hp x)).trans (hr _ hi)

end
end IsingStability.Stopped.Susc.Free.SL.Minus

