import Plus27Weights

/-! # A plus boundary interaction has full strength on each exterior direction -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d n : ℕ}

abbrev Stub (d n : ℕ) := slabBox d n × Fin d × Bool

def stubWeight (k : Stub d n) : ℝ :=
  if k.2.2 then
    if (k.1 k.2.1).val + 1 < 2*n+1 then 1/2 else 1
  else
    if (k.1 k.2.1).val = 0 then 1 else 1/2

def stubObs (k : Stub d n) (x : Spin (slabBox d n)) :=
  spinSign (x k.1) * spinSign (slabBoxEntry true x k.1 k.2.1 k.2.2)

theorem stubWeight_nonneg (k : Stub d n) : 0 ≤ stubWeight k := by
  unfold stubWeight
  split_ifs <;> norm_num

theorem stubObs_sign (k : Stub d n) : Sign (stubObs k) := by
  change Sign (fun x => spinSign (x k.1) * spinSign (slabBoxEntry true x k.1 k.2.1 k.2.2))
  apply Sign.mul (sign_at _)
  rcases k with ⟨i,j,a⟩
  cases a <;> simp only [slabBoxEntry,Bool.false_eq_true,↓reduceIte]
  · by_cases h : (i j).val = 0
    · simp only [ite_eq_left h]
      constructor <;> simp [spinSign]
    simp only [ite_eq_right h]
    exact sign_at _
  · by_cases h : (i j).val + 1 < 2*n+1
    · simp only [dite_eq_left h]
      exact sign_at _
    simp only [dite_eq_right h]
    constructor <;> simp [spinSign]

theorem stub_energy (J β : ℝ) (x : Spin (slabBox d n)) :
    -β * slabBoxHamiltonian J true x = exponent Finset.univ stubObs stubWeight (β*J) x := by
  rw [slabBoxHamiltonian,exponent,Fintype.sum_prod_type,← Finset.sum_neg_distrib,
    Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [slabBoxField,slabBoxExternal,← mul_add,← Finset.sum_add_distrib,Fintype.sum_prod_type,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [stubWeight,stubObs,Fintype.sum_bool,slabBoxEntry,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> ring

theorem sitePlus_mean (J β : ℝ) (v : slabBox d n) :
    sitePlus J β v = mean (exponent Finset.univ stubObs stubWeight (β*J)) (spinObs v) := by
  simp only [sitePlus,mean,slabBoxBoltzmann,bdNormalize,stub_energy,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end Susc.Free.SL
end
end IsingStability.Stopped
