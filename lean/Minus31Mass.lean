import Minus31Cond

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (p q : L → V) (b : V) (E : Finset L)

variable {K h : ℝ}

omit [DecidableEq L] in
theorem atom_nn (hK : 0 ≤ K) (h : ℝ) (A : Finset L) :
    0 ≤ part p q b K h (fun _ => 1) A := by
  unfold part
  refine Finset.sum_nonneg fun x _ => ?_
  split
  · rw [one_mul]
    exact weight_nn (FK.act_nn hK) _ _
  exact le_rfl

omit [DecidableEq L] in
theorem atom_low (hK : 0 ≤ K) (h : ℝ) (A : Finset L) (o : V) :
    -part p q b K h (fun _ => 1) A ≤ part p q b K h (fun x => spinSign (x o)) A := by
  unfold part
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · rw [one_mul,← neg_one_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [spinSign]; split <;> norm_num) (weight_nn (FK.act_nn hK) _ _)
  simp

theorem mean_top (A : Spin V → ℝ) (o : V) :
    mean A (fun x => spinSign (x o)) ≤ 1 := by
  rw [mean,div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty),one_mul]
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Real.exp_pos _).le
    (by dsimp only [spinSign]; split <;> norm_num)

omit [DecidableEq L] in
theorem mass_pos (hK : 0 ≤ K) (h : ℝ) :
    0 < ∑ z ∈ admissible p q b E, weight (FK.act K) h z := by
  let z : State V L := (fun _ => false, ∅)
  have hz : z ∈ admissible p q b E := (allowed _ _ _ _ _).mpr
    ⟨Finset.empty_subset _,rfl,fun i hi => (Finset.notMem_empty i hi).elim⟩
  refine Finset.sum_pos' (fun _ _ => weight_nn (FK.act_nn hK) _ _) ⟨z,hz,?_⟩
  simp only [weight,z,Finset.card_empty,pow_zero,one_mul]
  exact Real.exp_pos _

theorem by_ratio (K h : ℝ) (f : Spin V → ℝ) :
    fixMean (energy p q K h E) b f =
    (∑ z ∈ admissible p q b E, f z.1 * weight (FK.act K) h z) /
    (∑ z ∈ admissible p q b E, weight (FK.act K) h z) := by
  have he := expand_total p q b E K h (fun _ => 1)
  simp only [one_mul] at he
  rw [fixMean,← he,← expand_total,mul_div_mul_left _ _ (by positivity)]

end
end IsingStability.Stopped.Susc.Free.SL.Minus


