import DefectSum
import SiteCovariance
import SiteNorm
import ReducedMatrix

/-!
# A propagation matrix independent of the dephasing rate

The Z commutator of each Davies site vanishes. Its X commutator
does not see the dephasing part, so we pay only the norm bound at
κ = 0. Both commutators are still charged for each perturbation.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d L : ℕ} (J h β κ : ℝ)

theorem isingRate_mem (β ω : ℝ) : isingRate β ω ∈ Set.Icc (0:ℝ) 1 := by
  have hn := isingRate_pos β (-ω)
  rw [isingRate_neg] at hn
  exact ⟨(isingRate_pos β ω).le, by linarith⟩

theorem torusSite_norm (hk : 0 ≤ κ) (i : TorusSite d L)
    (O : Block (Spin (TorusSite d L))) :
    ‖observableDual (torusSiteGen J h β κ i) O‖ ≤ (2+2*κ)*‖O‖ := by
  rw [torusSiteGen_dual]
  exact heisenbergSite_norm _ _ _ _ _ (fullFlip_involutive i)
    (fun σ => by simp [fullFlip]) (isingRate_mem β) hk O

theorem torusSite_inducedNorm (hk : 0 ≤ κ) (i : TorusSite d L) :
    inducedNorm (observableDual (torusSiteGen J h β κ i)) ≤ 2 + 2 * κ :=
  inducedNorm_le _ _ (by positivity) (torusSite_norm J h β κ hk i)

theorem torusSite_defectCost (i k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    defectCost (torusSiteGen J h β κ i) k O ≤
      2 * ∑ l, (if k ∈ closedNbr i ∧ l ∈ closedNbr i then (1:ℝ) else 0) * fullQ l O := by
  have hb := local_defect_bound (fun l => l ∈ closedNbr i)
    (observableDual (torusSiteGen J h β 0 i)) 2 (by norm_num)
    (fun M => by simpa using torusSite_norm J h β 0 le_rfl i M)
    (fun M => torusSiteGen_kills J h β 0 i _ (pauliAverage_fixed _ M))
    (torusSiteGen_disjoint J h β 0 i) k false O
  unfold defectCost spinDefect
  rw [← torusSite_Z_comm, sub_self, norm_zero, add_zero, torusSiteGen_defect]
  refine hb.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by split <;> simp

theorem davies_defect_sum (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    defectCost (∑ i, torusSiteGen J h β κ i) k O ≤
      ∑ l, 2 * pairLoad (fun i a => a ∈ closedNbr i) (fun _ => 1) k l * fullQ l O :=
  defectCost_subfamily (fun i a => a ∈ closedNbr i) (fun _ => 1) (torusSiteGen J h β κ)
    Finset.univ k O (fun i => torusSite_defectCost J h β κ i k O)

variable (ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)] (s : Finset A)

/-- Full, uncut Davies part and any retained perturbation subfamily, on states. -/
def familyGen : EndBlock (Spin (TorusSite d L)) :=
  (∑ i, torusSiteGen J h β κ i) + ε • ∑ a ∈ s, onSupport (P a) (K a)

omit [Fintype A] in
theorem familyGen_gkls (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) :
    IsGKLS (familyGen J h β κ ε P K s) :=
  .add (.sum _ _ fun i _ => torusSiteGen_gkls J h β κ hk i)
    (.scale he (.sum _ _ fun a _ => onSupport_gkls (P a) (hK a)))

theorem familyGen_defect (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
    (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    defectCost (familyGen J h β κ ε P K s) k O ≤
      ∑ l, reducedMatrix P (perturbWeight P K) k l * fullQ l O := by
  unfold familyGen
  refine (defectCost_add _ _ k O).trans ?_
  simp only [reducedMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  exact add_le_add (davies_defect_sum J h β κ k O)
    (perturb_family_bound P K hK ε he he1 s k O)

end
end IsingStability.Stopped
