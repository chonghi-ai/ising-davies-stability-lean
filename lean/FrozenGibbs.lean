import HeatDiagonal
import DaviesSupport
import TorusGibbs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Heat-bath equilibrium with arbitrary frozen spins

The full graph energy is evaluated on configurations with the given exterior.
Terms wholly outside the active set contribute a common factor and cancel
in the partition function. Detailed balance holds flip by flip, even when
the active set is empty or the complement is empty.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def frozenProb (i : ↥I) (x : Spin ↥I) : ℝ :=
  torusProb J h β i.val (supportPatch (fun k => k ∈ I) τ x)

theorem frozenProb_mem (i : ↥I) (x : Spin ↥I) :
    frozenProb J h β I τ i x ∈ Set.Icc (0 : ℝ) 1 :=
  torusProb_mem J h β _ _

def frozenEnergy (x : Spin ↥I) : ℝ :=
  graphEnergy torusNbr J h (supportPatch (fun k => k ∈ I) τ x)

def frozenPartition : ℝ :=
  ∑ x : Spin ↥I, Real.exp (-β * frozenEnergy J h I τ x)

def frozenGibbs (x : Spin ↥I) : ℝ :=
  Real.exp (-β * frozenEnergy J h I τ x) / frozenPartition J h β I τ

theorem frozenPartition_pos : 0 < frozenPartition J h β I τ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem frozenGibbs_pos (x : Spin ↥I) : 0 < frozenGibbs J h β I τ x :=
  div_pos (Real.exp_pos _) (frozenPartition_pos J h β I τ)

theorem frozenGibbs_nonneg (x : Spin ↥I) : 0 ≤ frozenGibbs J h β I τ x :=
  (frozenGibbs_pos J h β I τ x).le

theorem frozenGibbs_sum : ∑ x, frozenGibbs J h β I τ x = 1 := by
  unfold frozenGibbs
  rw [← Finset.sum_div]
  exact div_self (frozenPartition_pos J h β I τ).ne'

theorem frozenPatch_flip (i : ↥I) (x : Spin ↥I) :
    supportPatch (fun k => k ∈ I) τ (fullFlip i x) =
      fullFlip i.val (supportPatch (fun k => k ∈ I) τ x) := by
  funext k
  by_cases hk : k ∈ I
  · rw [supportPatch_pos _ _ _ k hk]
    by_cases he : k = i.val
    · subst k
      simp [fullFlip, supportPatch_pos _ _ _ _ i.property]
    · have hne : (⟨k,hk⟩ : ↥I) ≠ i := fun h => he (congrArg Subtype.val h)
      rw [show fullFlip i x ⟨k,hk⟩ = x ⟨k,hk⟩ from Function.update_of_ne hne _ _,
        ← supportPatch_pos _ τ x k hk]
      exact (Function.update_of_ne he _ _).symm
  · rw [supportPatch_neg _ _ _ _ hk, ← supportPatch_neg _ τ x k hk]
    have hne : k ≠ i.val := fun he => hk (he.symm ▸ i.property)
    exact (Function.update_of_ne hne _ _).symm

def frozenRate (i : ↥I) (x : Spin ↥I) : ℝ :=
  isingRate β (torusLoss J h i.val (supportPatch (fun k => k ∈ I) τ x))

theorem frozen_heatQ_apply (f : Spin ↥I → ℝ) (x : Spin ↥I) :
    heatQ (frozenProb J h β I τ) f x =
      ∑ i, frozenRate J h β I τ i x * (f (fullFlip i x) - f x) := by
  rw [heatQ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frozenRate, torusLoss, isingRate_loss, weigh, frozenProb, torusProb,
    supportPatch_pos _ _ _ _ i.property]
  have hu : Function.update x i (x i) = x := Function.update_eq_self _ _
  change _ = (if x i then _ else _) * (f (Function.update x i (!(x i))) - f x)
  cases hi : x i <;> rw [hi] at hu <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hu, smul_eq_mul] <;> ring

theorem frozenRate_balance (hl : 3 ≤ L) (i : ↥I) (x : Spin ↥I) :
    frozenGibbs J h β I τ x * frozenRate J h β I τ i x =
      frozenGibbs J h β I τ (fullFlip i x) * frozenRate J h β I τ i (fullFlip i x) := by
  unfold frozenGibbs frozenRate frozenEnergy
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, frozenPatch_flip, torusLoss_eq_energy_diff hl,
    torusLoss_eq_energy_diff hl, fullFlip_involutive, isingRate_balance]

theorem frozenGibbs_generator (hl : 3 ≤ L) (f : Spin ↥I → ℝ) :
    ∑ x, frozenGibbs J h β I τ x * heatQ (frozenProb J h β I τ) f x = 0 := by
  simp only [frozen_heatQ_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_
  have hs := (fullFlip i).sum_comp (fun x =>
    frozenGibbs J h β I τ x * frozenRate J h β I τ i x * f x)
  exact (Finset.sum_congr rfl fun x _ => by rw [frozenRate_balance J h β I τ hl i x]).trans hs

theorem frozenGibbs_stationary (hl : 3 ≤ L) (J h β : ℝ)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (t : ℝ) (f : Spin ↥I → ℝ) :
    ∑ x, frozenGibbs J h β I τ x * evolveAt (heatQ (frozenProb J h β I τ)) t f x =
      ∑ x, frozenGibbs J h β I τ x * f x := by
  let Q := heatQ (frozenProb J h β I τ)
  let F (s : ℝ) := ∑ x, frozenGibbs J h β I τ x * evolveAt Q s f x
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have he (x : Spin ↥I) :
        HasDerivAt (fun u => evolveAt Q u f x) (Q (evolveAt Q s f) x) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin ↥I => ℝ) x).hasFDerivAt.comp_hasDerivAt
        s (evolveAt_deriv Q s f)
    have hs := HasDerivAt.fun_sum (u := Finset.univ)
      (fun x _ => (he x).const_mul (frozenGibbs J h β I τ x))
    exact hs.congr_deriv (frozenGibbs_generator J h β I τ hl _)
  have he : F t = F 0 := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa only [F, evolveAt_zero] using he

end
end IsingStability.Stopped

