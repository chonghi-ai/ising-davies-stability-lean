import MarkCountBoxes

/-! # Finite superposition of independent Poisson probabilities, including empty index types -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}

variable [Fintype I]

abbrev Alloc (I : Type) [Fintype I] (n : ℕ) := {v : I → ℕ // ∑ i, v i = n}

def allocProfile [DecidableEq I] (u : Fin n → I) : Alloc I n :=
  ⟨clockProfile u,clockProfile_sum u⟩

theorem alloc_surj [DecidableEq I] : Function.Surjective (allocProfile (I := I) (n := n)) := by
  rintro ⟨c,hc⟩
  obtain ⟨m,w,hw⟩ := profile_exists c
  have he : m = n := by rw [← clockProfile_sum w,hw,hc]
  subst m
  exact ⟨w,Subtype.ext hw⟩

abbrev allocationFinite (I : Type) [Fintype I] (n : ℕ) : Fintype (Alloc I n) := by
  classical
  exact Fintype.ofSurjective allocProfile alloc_surj

theorem poisson_fibre [DecidableEq I] (ρ : I → ℝ) (v : Alloc I n) :
    (∑ p : {p : Fin n → I // allocProfile p = v},
      Real.exp (-(∑ i, ρ i)) * (∏ j, ρ (p.val j)) / n.factorial) =
        ∏ i, poissonWeight (ρ i) (v.val i) := by
  obtain ⟨w,rfl⟩ := alloc_surj v
  let C := Fintype.card {p : Fin n → I // allocProfile p = allocProfile w}
  have hc : C = Fintype.card {p : Fin n → I // clockProfile p = clockProfile w} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)
  have hC : (C:ℝ) * (∏ i, ((clockProfile w i).factorial:ℝ)) = n.factorial := by
    rw [hc]
    exact_mod_cast clockProfile_factorial w
  have hd : 0 < (∏ i, ((clockProfile w i).factorial:ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have he (p : {p : Fin n → I // allocProfile p = allocProfile w}) :
      (∏ j, ρ (p.val j)) = ∏ k, ρ k ^ clockProfile w k :=
    (power_by_profile ρ p.val).trans (by rw [show clockProfile p.val = clockProfile w from
      congrArg Subtype.val p.property])
  simp only [he,poissonWeight,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  conv_rhs => dsimp only [allocProfile]
  rw [← Real.exp_sum,Finset.sum_neg_distrib,← mul_div_assoc,
    div_eq_div_iff (by positivity) hd.ne']
  conv_rhs => rw [← hC]
  unfold C
  ring

theorem poisson_superposition (ρ : I → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (n : ℕ)
    [Fintype (Alloc I n)] :
    (∑ c : Alloc I n, ∏ i, ENNReal.ofReal (poissonWeight (ρ i) (c.val i))) =
      ENNReal.ofReal (poissonWeight (∑ i, ρ i) n) := by
  classical
  have hn (v : Alloc I n) (i : I) := poisson_weight_nonneg _ (hρ i) (v.val i)
  simp_rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn _ i)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => Finset.prod_nonneg fun i _ => hn v i)]
  simp_rw [← poisson_fibre ρ]
  rw [Fintype.sum_fiberwise allocProfile
    (fun p : Fin n → I => Real.exp (-(∑ i, ρ i)) * (∏ j, ρ (p j)) / n.factorial)]
  rw [← Finset.sum_div,← Finset.mul_sum,poissonWeight]
  have he := Fintype.prod_sum (fun (_ : Fin n) (i : I) => ρ i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  rw [he]

end ClockGrid
end
end IsingStability.Stopped

