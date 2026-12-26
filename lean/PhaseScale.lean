import PhaseCube

/-!
# Dimensionless parameters and a change of field sign

The symmetric bond sum in graphEnergy includes the factor one half.
Both identities are exact for arbitrary finite frozen regions.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def phaseSwap (A : Type) : Spin A ≃ Spin A where
  toFun z := fun k => !(z k)
  invFun z := fun k => !(z k)
  left_inv z := by funext i; exact Bool.not_not (z i)
  right_inv z := by funext i; exact Bool.not_not (z i)

theorem phaseSwap_sign {A : Type} (z : Spin A) (i : A) :
    spinSign (phaseSwap A z i) = -spinSign (z i) := by
  change spinSign (!(z i)) = _
  cases z i <;> norm_num [spinSign]

variable {d L : ℕ} (J h β : ℝ)

theorem graphEnergy_scale {A : Type} [Fintype A] [DecidableEq A] (N : A → Finset A) (z : Spin A) :
    graphEnergy N (β*J) (β*h) z = β * graphEnergy N J h z := by
  have hs (i j : A) : neighborWeight N (β*J) i j = β * neighborWeight N J i j := by
    simp only [neighborWeight]
    split <;> simp
  have hb : isingBond (neighborWeight N (β*J)) z z = β * isingBond (neighborWeight N J) z z := by
    simp only [isingBond, hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [graphEnergy,isingEnergy,hb,mul_sub, Finset.mul_sum, mul_assoc]
  ring

theorem graphEnergy_swap {A : Type} [Fintype A] [DecidableEq A] (N : A → Finset A) (z : Spin A) :
    graphEnergy N J (-h) (phaseSwap A z) = graphEnergy N J h z := by
  simp [graphEnergy,isingEnergy,isingBond,phaseSwap_sign,Finset.sum_neg_distrib]

variable (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem frozenGibbs_scale (x : Spin ↥I) :
    frozenGibbs (β*J) (β*h) 1 I τ x = frozenGibbs J h β I τ x := by
  simp only [frozenGibbs,frozenPartition,frozenEnergy,graphEnergy_scale,one_mul,neg_mul]

theorem frozenEnergy_swap (x : Spin ↥I) :
    frozenEnergy J (-h) I (phaseSwap _ τ) (phaseSwap _ x) = frozenEnergy J h I τ x := by
  unfold frozenEnergy
  rw [← graphEnergy_swap J h]
  congr 1
  funext j
  change _ = !(supportPatch (fun k => k ∈ I) τ x j)
  by_cases hj : j ∈ I
  · rw [supportPatch_pos _ _ _ _ hj,supportPatch_pos _ _ _ _ hj]
    rfl
  · rw [supportPatch_neg _ _ _ _ hj,supportPatch_neg _ _ _ _ hj]
    rfl

theorem frozenPartition_swap :
    frozenPartition J (-h) β I (phaseSwap _ τ) = frozenPartition J h β I τ := by
  unfold frozenPartition
  rw [← (phaseSwap ↥I).sum_comp (fun x => Real.exp (-β*frozenEnergy J (-h) I (phaseSwap _ τ) x))]
  simp only [frozenEnergy_swap]

theorem frozenGibbs_swap (x : Spin ↥I) :
    frozenGibbs J (-h) β I (phaseSwap _ τ) (phaseSwap _ x) = frozenGibbs J h β I τ x := by
  rw [frozenGibbs, frozenEnergy_swap, frozenPartition_swap, frozenGibbs]

theorem frozenProb_scale (i : ↥I) (x : Spin ↥I) :
    frozenProb (β*J) (β*h) 1 I τ i x = frozenProb J h β I τ i x := by
  simp only [frozenProb,torusProb,isingProb_tanh,graphField]
  ring_nf

end
end IsingStability.Stopped
