import Cut27Necessity
import Cut27Exact

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
open Filter Topology
variable {d r n : ℕ} {J β : ℝ}

/-- All faces incident with a boundary site count separately. -/
def test (d r : ℕ) (K : ℝ) :=
  Real.tanh K * faceSum d r (finiteCorr K (cube d (r+1)) 0)

theorem test_continuous (d r : ℕ) : Continuous (test d r) := by
  have h₁ := Real.continuous_exp
  have h₂ := Real.continuous_exp.comp (show Continuous (fun x : ℝ => -x) from continuous_id.neg)
  have ht : Continuous Real.tanh := by
    change Continuous (fun b : ℝ => Real.tanh b)
    simp only [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
    exact ((h₁.sub h₂).div_const 2).div ((h₁.add h₂).div_const 2)
      (fun b => ne_of_gt (div_pos (add_pos (Real.exp_pos b) (Real.exp_pos (-b)))
        (show (0:ℝ) < 2 from zero_lt_two)))
  exact ht.mul (continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_finite _ _ _))

theorem test_nonneg (d r : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ test d r K :=
  mul_nonneg (tanh_bounds hK).1 (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (finiteCorr_nonneg hK _ _ _))

theorem iterate (hJ : 0 ≤ J) (hb : 0 ≤ β) (d r k n : ℕ) :
    boxPlus d J β (n+k*(r+2)) ≤ test d r (β*J)^k * boxPlus d J β n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,pow_succ',mul_assoc]
    exact (cut_faces hJ hb le_rfl d).trans
      (mul_le_mul_of_nonneg_left ih (test_nonneg d r (mul_nonneg hb hJ)))

theorem test_ordered (hJ : 0 ≤ J) (hb : 0 ≤ β) (hm : 0 < slabMStar d J β) (r : ℕ) :
    1 ≤ test d r (β*J) := by
  have hl := slabMStar_limit d J β hJ hb
  have he := le_of_tendsto_of_tendsto (hl.comp (tendsto_add_atTop_nat (r+2)))
    (hl.const_mul (test d r (β*J)))
    (Eventually.of_forall (fun n => cut_faces hJ hb (n := n) (r := r) le_rfl d))
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact he) hm

theorem test_excluded (hJ : 0 ≤ J) (hb : 0 ≤ β) (he : criticalBeta d J ≤ ENNReal.ofReal β)
    (r : ℕ) : 1 ≤ test d r (β*J) := by
  obtain ⟨hc,hh⟩ := excluded_glb hb he
  have ht : Continuous (fun b => test d r (b*J)) :=
    (test_continuous d r).comp (continuous_id.mul continuous_const)
  refine ge_of_tendsto ((ht.tendsto β).mono_left (nhdsWithin_le_nhds : 𝓝[>] β ≤ 𝓝 β)) ?_
  filter_upwards [self_mem_nhdsWithin] with b h
  exact test_ordered hJ (hb.trans (le_of_lt h)) (order_above hJ hc (hh.trans_lt h)) r

theorem test_below (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : test d r (β*J) < 1) :
    ENNReal.ofReal β < criticalBeta d J :=
  lt_of_not_ge fun he => ht.not_ge (test_excluded hJ hb he r)

end
end IsingStability.Stopped.Susc.Free.SL
