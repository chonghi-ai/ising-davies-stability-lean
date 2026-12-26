import Cov30Compare

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

variable {d L : ℕ} (J β : ℝ) (I : Finset (TorusSite d L))

def coupling (i j : ↥I) := β * (J * bdAdj I i j)

theorem scaled_bond (x : Spin ↥I) :
    (∑ i, ∑ j, coupling J β I i j * spinSign (x i) * spinSign (x j)) =
      β * isingBond (fun i j => J * bdAdj I i j) x x := by
  simp only [isingBond,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold coupling
  ring

theorem bdLaw_energy (hJ : 0 ≤ J) (g : ↥I → ℝ) :
    bdLaw (bdMatrix J I) ((1+4*d*J)*β) g =
      bdNormalize (energy (coupling J β I) Finset.univ g) := by
  refine bd_normalize_shift _ _ (-β/2 * (1+2*d*J) * I.card) ?_
  intro x
  have he := bd_induced_exponent J β I hJ 0 x
  rw [smul_zero,bdExponent,inducedEnergy,isingEnergy] at he
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,zero_dotProduct,add_zero] at he
  rw [bdExponent,he,energy,scaled_bond,dotProduct]
  simp only [Function.comp_apply]
  ring

theorem bdLaw_E (hJ : 0 ≤ J) (g : ↥I → ℝ) (F : Spin ↥I → ℝ) :
    (∑ x, bdLaw (bdMatrix J I) ((1+4*d*J)*β) g x * F x) =
      E (coupling J β I) Finset.univ g F := by
  rw [bdLaw_energy J β I hJ,law_E]

theorem energy_zero (x : Spin ↥I) :
    energy (coupling J β I) Finset.univ 0 x = -β * inducedEnergy J I 0 x := by
  rw [energy,scaled_bond,inducedEnergy,isingEnergy]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  ring

theorem torus_pair (i j : ↥(bdAll d L)) :
    pair (coupling J β (bdAll d L)) Finset.univ 0 j i = Susc.corr J β i.val j.val := by
  rw [pair,law_E,← bdUniv_pair J β i j]
  simp only [bdNormalize,energy_zero,inducedZeroLaw,mul_assoc]

end
end IsingStability.Stopped.DSS
