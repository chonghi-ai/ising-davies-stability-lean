import BDPinningDefs

/-! # Soft pinning by a linear magnetic field and an exact mismatch penalty -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Classical
variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def bdForget (x : Spin ↥(bdAll d L)) : Spin (TorusSite d L) :=
  fun k => x ⟨k,Finset.mem_univ _⟩

theorem bdAll_sum (f : ↥(bdAll d L) → ℝ) :
    ∑ i, f i = ∑ j, f ⟨j,Finset.mem_univ _⟩ := by
  exact Finset.sum_bij (fun i _ => i.val) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ e => Subtype.ext e)
    (fun j hj => ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

theorem bd_full_energy (x : Spin ↥(bdAll d L)) :
    inducedEnergy J (bdAll d L) (fun _ => h) x = graphEnergy torusNbr J h (bdForget x) := by
  simp only [inducedEnergy,graphEnergy,isingEnergy,isingBond,bdAll_sum,bdForget,bdAdj,
    Matrix.of_apply,neighborWeight,mul_ite,mul_one,mul_zero]

def bdMismatch (x : Spin ↥(bdAll d L)) : ℝ :=
  ∑ j : ↥(bdAll d L), if j.val ∈ I ∨ τ j.val = x j then (0 : ℝ) else 1

def bdPenalized (n : ℕ) (x : Spin ↥(bdAll d L)) : ℝ :=
  -β * graphEnergy torusNbr J h (bdForget x) - bdMismatch I τ x * n

theorem bdPinLaw_penalty (hJ : 0 ≤ J) (n : ℕ) :
    bdPinLaw J h β I τ n = bdNormalize (bdPenalized J h β I τ n) := by
  let U := bdAll d L
  let a (j : ↥U) : ℝ := if j.val ∈ I then 0 else n/2
  refine bd_normalize_shift _ _ (-β/2 * (1+2*d*J) * U.card + ∑ j, a j) ?_
  intro x
  have he := bd_induced_exponent J β U hJ (fun _ => h) x
  unfold bdExponent at he
  rw [bd_full_energy] at he
  have hf : bdPinField h β I τ n ⬝ᵥ (spinSign ∘ x) =
      (β • (fun _ : ↥U => h)) ⬝ᵥ (spinSign ∘ x) + ∑ j, a j - bdMismatch I τ x * n := by
    rw [bdMismatch,dotProduct,dotProduct,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val ∈ I
    · simp [bdPinField,hj,a]
    cases hτ : τ j.val <;> cases hx : x j <;>
      simp [a,bdPinField,spinSign,hτ,hx,hj] <;> ring
  dsimp only [bdExponent,bdPenalized]
  rw [hf]
  linarith only [he]

end
end IsingStability.Stopped

