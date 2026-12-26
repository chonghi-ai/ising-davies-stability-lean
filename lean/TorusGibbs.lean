import SiteLocality
import Stationary

/-!
# The finite torus Gibbs state

The Ising energy counts each undirected bond once. Energy losses give
detailed balance for every spin flip. Pair the diagonal Gibbs state
with arbitrary observables to prove stationarity site by site, including
when the dephasing parameter is zero.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ}

theorem torus_energy_formula (J h : ℝ) (σ : Spin (TorusSite d L)) :
    graphEnergy torusNbr J h σ =
      -J / 2 * (∑ i, ∑ j ∈ torusNbr i, spinSign (σ i) * spinSign (σ j)) -
      h * ∑ i, spinSign (σ i) := by
  have hb : isingBond (neighborWeight torusNbr J) σ σ =
      J * ∑ i, ∑ j ∈ torusNbr i, spinSign (σ i) * spinSign (σ j) := by
    rw [isingBond, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [neighborWeight, ite_mul, zero_mul, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun j => j ∈ torusNbr i) = torusNbr i by ext; simp,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
  rw [graphEnergy, isingEnergy, hb, ← Finset.mul_sum]
  ring

theorem torusLoss_eq_energy_diff (hl : 3 ≤ L) (J h : ℝ) (i : TorusSite d L)
    (σ : Spin (TorusSite d L)) :
    torusLoss J h i σ = graphEnergy torusNbr J h σ -
      graphEnergy torusNbr J h (fullFlip i σ) :=
  (graphEnergy_flip torusNbr J h torusNbr_symm i (torusNbr_loopless hl i) σ).symm

def gibbsPartition (d L : ℕ) (J h β : ℝ) : ℝ :=
  ∑ σ : Spin (TorusSite d L), Real.exp (-β * graphEnergy torusNbr J h σ)

def gibbsProb (J h β : ℝ) (σ : Spin (TorusSite d L)) : ℝ :=
  Real.exp (-β * graphEnergy torusNbr J h σ) / gibbsPartition d L J h β

def torusGibbs (d L : ℕ) (J h β : ℝ) : Block (Spin (TorusSite d L)) :=
  Matrix.diagonal fun σ => (gibbsProb J h β σ : ℂ)

theorem gibbsPartition_pos (d L : ℕ) (J h β : ℝ) : 0 < gibbsPartition d L J h β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem gibbsProb_pos (J h β : ℝ) (σ : Spin (TorusSite d L)) : 0 < gibbsProb J h β σ :=
  div_pos (Real.exp_pos _) (gibbsPartition_pos _ _ _ _ _)

theorem gibbsProb_sum (d L : ℕ) (J h β : ℝ) :
    ∑ σ : Spin (TorusSite d L), gibbsProb J h β σ = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  exact div_self (gibbsPartition_pos d L J h β).ne'

open scoped ComplexOrder in
theorem gibbs_state (d L : ℕ) (J h β : ℝ) : IsState (torusGibbs d L J h β) := by
  constructor
  · have hd : (torusGibbs d L J h β).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i =>
        Complex.nonneg_iff.mpr ⟨(gibbsProb_pos J h β i).le, rfl⟩
    refine ⟨hd.isHermitian, fun w => ?_⟩
    have hq := (Complex.nonneg_iff.mp (hd.dotProduct_mulVec_nonneg w)).1
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, ← mul_assoc] at hq
    exact hq
  · simp only [matrixTrace_apply, torusGibbs, Matrix.diagonal_apply_eq,
      ← Complex.ofReal_sum, gibbsProb_sum, Complex.ofReal_one]

theorem gibbs_balance (hl : 3 ≤ L) (J h β : ℝ) (i : TorusSite d L)
    (σ : Spin (TorusSite d L)) :
    gibbsProb J h β σ * isingRate β (torusLoss J h i σ) =
      gibbsProb J h β (fullFlip i σ) * isingRate β (torusLoss J h i (fullFlip i σ)) := by
  rw [gibbsProb, gibbsProb, div_mul_eq_mul_div, div_mul_eq_mul_div,
    torusLoss_eq_energy_diff hl, torusLoss_eq_energy_diff hl, fullFlip_involutive,
    isingRate_balance]

theorem gibbs_site (hl : 3 ≤ L) (J h β κ : ℝ) (hk : 0 ≤ κ) (i : TorusSite d L) :
    torusSiteGen J h β κ i (torusGibbs d L J h β) = 0 := by
  apply matrixTrace_separates
  intro O
  rw [matrixTrace_mul_comm, observableDual_trace _ (torusSiteGen_gkls J h β κ hk i),
    Matrix.mul_zero, map_zero]
  simp only [matrixTrace_apply, torusGibbs, Matrix.diagonal_mul, torusSiteGen_entry,
    and_self, ↓reduceIte, add_self_div_two, zero_smul, sub_zero, Complex.real_smul,
    mul_sub, ← mul_assoc, ← Complex.ofReal_mul, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_
  have hs := (fullFlip i).sum_comp (fun σ =>
    ((gibbsProb J h β σ * isingRate β (torusLoss J h i σ) : ℝ) : ℂ) * O σ σ)
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans hs
  rw [gibbs_balance hl J h β i σ]

theorem gibbs_stationary (hl : 3 ≤ L) (J h β κ : ℝ) (hk : 0 ≤ κ) :
    StationaryState (∑ i : TorusSite d L, torusSiteGen J h β κ i) (torusGibbs d L J h β) := by
  refine (stationary_iff_generator _ _).mpr ⟨gibbs_state d L J h β, ?_⟩
  rw [sum_at]
  exact Finset.sum_eq_zero fun i _ => gibbs_site hl J h β κ hk i

end
end IsingStability.Stopped
