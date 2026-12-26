import Peierls28Bridge

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {n k : ℕ} {A : Finset Bond} {K : ℝ}

def clash (A : Finset Bond) (x : Spin (SL.Vertex 2 n)) :=
  ∀ e ∈ A, relSpin x e.1 ≠ relSpin x (tip e)

theorem edge_minus {a b : Bool} (hab : a ≠ b) : spinSign a * spinSign b = -1 := by
  cases a <;> cases b <;> norm_num [spinSign] at *

theorem edge_plus {a b : Bool} (hab : a = b) : spinSign a * spinSign b = 1 := by
  subst b
  cases a <;> norm_num [spinSign]

theorem change_log (K : ℝ) (x : Spin (SL.Vertex 2 n)) (hx : clash A x)
    {y : PhaseSite 2 → Bool} (hy : ∀ z, z ∉ cube 2 n → y z = true)
    (hs : ∀ e : Bond, (y e.1 ≠ y (tip e) ↔ e ∈ A)) :
    logWt p0 q0 K (H 2 n) (turn (mask n y) x) - logWt p0 q0 K (H 2 n) x =
    ((crossed n A).card : ℝ) * (2*K) := by
  rw [logWt,logWt,← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.sum_const,crossed,
      Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hm := primal_ne (mask n y) l
  rw [read_mask hy,hs] at hm
  have ht := ((sign_at (p0 l)).mul (sign_at (q0 l))).2 (mask n y) x
  dsimp only at ht
  rw [ht]
  by_cases h : primal l ∈ A
  · rw [ite_eq_left h,edge_minus (hm.mp h),edge_minus ((rel_ne x l).mp (hx _ h))]
    ring
  · rw [ite_eq_right h,edge_plus (not_ne_iff.mp (mt hm.mpr h)),one_mul,sub_self]

def mass (K : ℝ) (x : Spin (SL.Vertex 2 n)) :=
  Real.exp (logWt p0 q0 K (H 2 n) x)

open Classical in
def part (K : ℝ) (A : Finset Bond) (x : Spin (SL.Vertex 2 n)) :=
  if clash A x then mass K x else 0

theorem part_nonneg (K : ℝ) (A : Finset Bond) (x : Spin (SL.Vertex 2 n)) :
    0 ≤ part K A x := by
  rw [part]
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem mass_total_pos (n : ℕ) (K : ℝ) :
    0 < ∑ x : Spin (SL.Vertex 2 n), mass K x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem log_nonneg {K : ℝ} (h : Real.log 8 ≤ 2*K) : 0 ≤ K := by
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)]

theorem contour_bound (hK : Real.log 8 ≤ 2*K) (ha : A ∈ Candidates n k) :
    ∑ x : Spin (SL.Vertex 2 n), part K A x ≤
      (1/8 : ℝ)^k * ∑ x : Spin (SL.Vertex 2 n), mass K x := by
  classical
  obtain ⟨hk,y,hy,hs⟩ := candidates_spec ha
  have hk' : (k:ℝ) ≤ ((crossed n A).card : ℝ) := by
    exact_mod_cast hk ▸ crossed_card (n := n) (A := A) ⟨y,hy,hs⟩
  have hr : (1/8 : ℝ)^k = Real.exp (k * (-Real.log 8)) := by
    rw [Real.exp_natCast_mul,Real.exp_neg,Real.exp_log (by norm_num),one_div]
  rw [hr,← (turn (mask n y)).sum_comp (mass K), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [part]
  split
  · rename_i hx
    rw [mass,mass,← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul hk' hK (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
    linarith only [h,change_log K x hx hy hs]
  · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

end Susc.Free.Pei
end
end IsingStability.Stopped
