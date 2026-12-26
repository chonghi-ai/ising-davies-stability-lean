import Peierls28Weight
import Peierls28Length
import Dual28Detect

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {n k : ℕ} {K : ℝ}

theorem sum_eval (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2*(j+2):ℕ) : ℝ) * (1/2 : ℝ)^(2*(j+2)) =
      7/18 - (7/18+(N:ℝ)/6)*(1/4 : ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,pow_succ (1/4:ℝ),pow_mul,pow_add,
      show (1/2:ℝ)^2 = 1/4 by norm_num]
    push_cast
    ring

theorem sum_bound (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2*(j+2):ℕ) : ℝ) * (1/2 : ℝ)^(2*(j+2)) ≤ 7/18 := by
  rw [sum_eval]
  exact sub_le_self _ (by positivity)

def batch (n k : ℕ) (K : ℝ) (x : Spin (SL.Vertex 2 n)) :=
  ∑ A ∈ Candidates n k, part K A x

theorem batch_nonneg (k : ℕ) (K : ℝ) (x : Spin (SL.Vertex 2 n)) :
    0 ≤ batch n k K x := Finset.sum_nonneg fun A _ => part_nonneg K A x

theorem batch_bound (n k : ℕ) (hK : Real.log 8 ≤ 2*K) :
    ∑ x : Spin (SL.Vertex 2 n), batch n k K x ≤
      ((k : ℝ) * (1/2 : ℝ)^k) * ∑ x : Spin (SL.Vertex 2 n), mass K x := by
  unfold batch
  rw [Finset.sum_comm]
  let P := ∑ x : Spin (SL.Vertex 2 n), mass K x
  have hP : 0 ≤ P := (mass_total_pos n K).le
  have hk : ((Candidates n k).card : ℝ) ≤ (k : ℝ)*4^k := by
    exact_mod_cast candidates_card n k
  refine (Finset.sum_le_sum (fun _ ha => contour_bound hK ha)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hk (show 0 ≤ (1/8:ℝ)^k * P by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (k:ℝ), ← mul_pow]
  norm_num [P]

def bad (K : ℝ) (i : ↥(cube 2 n)) (x : Spin (SL.Vertex 2 n)) :=
  if x (some i) = x none then 0 else mass K x

theorem cover (K : ℝ) (i : ↥(cube 2 n)) (hi : i.val = 0)
    (x : Spin (SL.Vertex 2 n)) : bad K i x ≤
      ∑ k ∈ Finset.range ((H 2 n).card + 1), batch n (2*(k+2)) K x := by
  rw [bad]
  split
  · exact Finset.sum_nonneg (fun k _ => batch_nonneg (2*(k+2)) K x)
  rename_i hx
  obtain ⟨k,hkpos,A,ha,hxA⟩ := detect n (relSpin x) (rel_plus x) (rel_minus x i hi hx)
  obtain ⟨j,rfl⟩ := admissible_length hkpos ha
  have hl := length_le ha
  have hk : j ∈ Finset.range ((H 2 n).card + 1) :=
    Finset.mem_range.mpr (by omega)
  have ht : part K A x = mass K x := by rw [part, ite_eq_left (show clash A x from hxA)]
  rw [← ht]
  exact (Finset.single_le_sum (f := fun B => part K B x) (fun B _ => part_nonneg K B x) ha).trans
    (Finset.single_le_sum (f := fun j => batch n (2*(j+2)) K x) (fun j _ => batch_nonneg (2*(j+2)) K x) hk)

theorem bad_bound (hK : Real.log 8 ≤ 2*K) (i : ↥(cube 2 n)) (hi : i.val = 0) :
    ∑ x : Spin (SL.Vertex 2 n), bad K i x ≤ (7/18)*∑ x : Spin (SL.Vertex 2 n), mass K x := by
  refine (Finset.sum_le_sum (fun x _ => cover K i hi x)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun k _ => batch_bound n (2*(k+2)) hK)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_bound _) (mass_total_pos n K).le

theorem obs_eq (K : ℝ) (i : ↥(cube 2 n)) (x : Spin (SL.Vertex 2 n)) :
    spinSign (x (some i)) * spinSign (x none) * mass K x = mass K x - 2*bad K i x := by
  rw [bad]
  split
  · rename_i he
    rw [edge_plus he]
    ring
  · rename_i he
    rw [edge_minus he]
    ring

theorem planar_bound (J β : ℝ) (hK : Real.log 8 ≤ 2*(β*J)) (m : ℕ) :
    2/9 ≤ boxPlus 2 J β m := by
  let i : ↥(cube 2 m) := ⟨0,(cube_mem _).mpr fun _ => by simp⟩
  rw [← ghost_centre J β i rfl, SL.corr]
  apply (le_div_iff₀ (mass_total_pos m (β*J))).mpr
  change 2/9 * (∑ x : Spin (SL.Vertex 2 m), mass (β*J) x) ≤
    ∑ x, spinSign (x (some i)) * spinSign (x none) * mass (β*J) x
  simp only [obs_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [bad_bound hK i rfl]

end Susc.Free.Pei
end
end IsingStability.Stopped
