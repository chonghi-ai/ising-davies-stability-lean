import SlabGeoBoxHeat
import BDMatrixGibbs

/-! # The intrinsic finite-box energy counts each horizontal bond exactly once -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

/-- Sum the contributions of the two exterior faces in each coordinate.
For a singleton interval both faces count. -/
def slabBoxExternal (J : ℝ) (b : Bool) (i : slabBox d n) : ℝ :=
  J * ∑ j : Fin d, ((if (i j).val+1 < 2*n+1 then 0 else spinSign b) +
      (if (i j).val = 0 then spinSign b else 0))

theorem slabBoxExternal_double (J : ℝ) (b : Bool) (i : slabBox d n) :
    slabBoxField J b i (fun _ => false) + slabBoxField J b i (fun _ => true) =
    2 * slabBoxExternal J b i := by
  rw [slabBoxField,slabBoxField,slabBoxExternal,← mul_add,← Finset.sum_add_distrib,
    mul_left_comm]
  apply congrArg (J * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool,slabBoxEntry,Bool.false_eq_true,↓reduceIte]
  cases b <;> split_ifs <;> norm_num [spinSign]

theorem slabBoxExternal_eq (J : ℝ) (hN : 2*n+5 ≤ N) (b : Bool) (i : slabBox d n) :
    bdSiteField J (2*J) (slabCore d N n) (slabSide b) (slabBoxEquiv d hN i) =
    slabBoxExternal J b i := by
  have he (a : Bool) := (bd_induced_field J (2*J) (slabCore d N n) (slabSide b)
    (slabBoxEquiv d hN i) (fun _ => a)).trans
      (slabBoxField_eq J hN b i (fun _ => a))
  have hp := he true
  have hm := he false
  simp only [isingField,Function.comp_def,spinSign,↓reduceIte,Bool.false_eq_true,
    mul_one,mul_neg,Finset.sum_neg_distrib] at hp hm
  linarith only [hp,hm,slabBoxExternal_double J b i]

/-- The local field sum counts interior bonds twice and outer bonds once.
Adding the exterior contribution again restores multiplicity two everywhere. -/
def slabBoxHamiltonian (J : ℝ) (b : Bool) (x : Spin (slabBox d n)) : ℝ :=
  -(∑ i, spinSign (x i) * (slabBoxField J b i x + slabBoxExternal J b i)) / 2

theorem slabBoxHamiltonian_eq (J : ℝ) (hN : 2*n+5 ≤ N) (b : Bool)
    (x : Spin ↥(slabCore d N n)) :
    inducedEnergy J (slabCore d N n) (bdSiteField J (2*J) (slabCore d N n) (slabSide b)) x =
      slabBoxHamiltonian J b (x ∘ slabBoxEquiv d hN) := by
  let e := slabBoxEquiv d hN
  let g := bdSiteField J (2*J) (slabCore d N n) (slabSide b)
  let W := fun i j => J * bdAdj (slabCore d N n) i j
  have he : ∑ i, spinSign ((x ∘ e) i) *
      (slabBoxField J b i (x ∘ e) + slabBoxExternal J b i) =
      isingBond W x x + 2 * ∑ k, g k * spinSign (x k) := by
    rw [isingBond,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    have hf : isingField W g (e i) x = slabBoxField J b i (x ∘ e) :=
      (bd_induced_field _ _ _ _ _ _).trans (slabBoxField_eq J hN b i x)
    have hu : g (e i) = slabBoxExternal J b i := slabBoxExternal_eq J hN b i
    rw [← hf,← hu,isingField,Function.comp_apply]
    ring
  change isingEnergy W g x = slabBoxHamiltonian J b (x ∘ e)
  rw [isingEnergy,slabBoxHamiltonian,he]
  ring

end
end IsingStability.Stopped
