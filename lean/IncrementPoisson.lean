import IncrementProfile

/-! # Forgetting marks gives independent site counts and the superposed Poisson count -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {A : Type} [Fintype A] (s : Finset ℝ)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)

def lengthEquiv (n : ℕ) :
    ((Fin n → A) × (Fin n → ↥s)) ≃
      {w : ClockRecord A s // w.1 = n} where
  toFun p := ⟨⟨n,p⟩,rfl⟩
  invFun w := w.property ▸ w.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k,p⟩,hk⟩
    change k = n at hk
    subst k
    rfl

include hs h1

theorem sum_cells (n : ℕ) : (∑ m : Fin n → ↥s, cellProduct s m) = 1 := by
  have e : (∑ x : ↥s, Midpoint.mass s x.val) = 1 := by
    rw [Finset.sum_coe_sort s (Midpoint.mass s),Midpoint.mass_total s hs h1]
  exact wordMass_total (fun x : ↥s => Midpoint.mass s x.val) e n

theorem profile_weight [DecidableEq A] (t : ℝ) (c : A → ℕ) :
    pushMass profile (clockRecordWeight s t) c = ∏ i, poissonWeight t (c i) := by
  obtain ⟨n,u,rfl⟩ := profile_exists c
  rw [pushMass,← (countsEquiv u).tsum_eq,tsum_fintype,Fintype.sum_prod_type]
  refine Eq.trans ?_ (orderedClock_profile t u)
  apply Fintype.sum_congr
  intro v
  change (∑ m : Fin n → ↥s, orderedClockMass A t n * cellProduct s m) = _
  rw [← Finset.mul_sum,sum_cells s hs h1,mul_one]

theorem length_weight [Nonempty A] (t : ℝ) (n : ℕ) :
    pushMass (fun w : ClockRecord A s => w.1) (clockRecordWeight s t) n =
      poissonWeight (Fintype.card A * t) n := by
  rw [pushMass,← (lengthEquiv s n).tsum_eq,tsum_fintype,Fintype.sum_prod_type]
  change (∑ _ : Fin n → A, ∑ m : Fin n → ↥s, orderedClockMass A t n * cellProduct s m) = _
  simp only [← Finset.mul_sum,sum_cells s hs h1,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  rw [orderedClock_superpose]
  have hne : (Fintype.card A:ℝ) ≠ 0 := by positivity
  rw [div_pow,one_pow]
  field_simp

end ClockGrid
end
end IsingStability.Stopped
