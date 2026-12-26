import SuscBlock
import BDTransfer

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

/-- Remove the universal-set subtype, on configurations and their coordinates. -/
def bdUnivSpin (d L : ℕ) : Spin ↥(bdAll d L) ≃ Spin (TorusSite d L) where
  toFun := bdForget
  invFun x := fun i => x i.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem bdUniv_prob (x : Spin ↥(bdAll d L)) :
    bdNormalize (fun y => -β * inducedEnergy J (bdAll d L) (fun _ => h) y) x =
      gibbsProb J h β (bdForget x) := by
  have he := Equiv.sum_comp (bdUnivSpin d L)
    (fun y => Real.exp (-β * graphEnergy torusNbr J h y))
  simp only [bdNormalize,bd_full_energy,gibbsProb,gibbsPartition]
  rw [← he]
  rfl

theorem bdUniv_zero (x : Spin ↥(bdAll d L)) :
    inducedZeroLaw J (bdAll d L) β x = gibbsProb J 0 β (bdForget x) :=
  bdUniv_prob J 0 β x

theorem bdUniv_pair (i j : ↥(bdAll d L)) :
    ∑ x, inducedZeroLaw J (bdAll d L) β x * spinSign (x i) * spinSign (x j) =
      Susc.corr J β i.val j.val := by
  simp only [bdUniv_zero,mul_assoc]
  exact Equiv.sum_comp (bdUnivSpin d L)
    (fun x => gibbsProb J 0 β x * (spinSign (x i.val) * spinSign (x j.val)))

theorem bdUniv_row (i : ↥(bdAll d L)) :
    bdRow (inducedZeroLaw J (bdAll d L) β) i = ∑ j, Susc.corr J β i.val j := by
  simp only [bdRow,bdUniv_pair]
  exact bdAll_sum (fun j : ↥(bdAll d L) => Susc.corr J β i.val j.val)

/-- Exact row for the normalized full-torus matrix at the final temperature. -/
theorem bdLaw_row (hJ : 0 ≤ J) (i : ↥(bdAll d L)) :
    bdRow (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) 0) i =
      ∑ j, Susc.corr J β i.val j := by
  have hs : 0 < 1+4*d*J := by positivity
  rw [bdLaw_zero_field J _ hJ, mul_div_cancel_left₀ _ hs.ne',bdUniv_row]

theorem bdLaw_row_iff (hJ : 0 ≤ J) (X : ℝ) :
    (∀ i : ↥(bdAll d L), bdRow (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) 0) i ≤ X) ↔
    ∀ i : TorusSite d L, ∑ j, Susc.corr J β i j ≤ X := by
  simp only [bdLaw_row J β hJ]
  exact ⟨fun h i => h ⟨i,Finset.mem_univ _⟩,fun h i => h i.val⟩

end
end IsingStability.Stopped
