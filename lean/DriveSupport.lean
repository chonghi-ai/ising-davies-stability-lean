import SpinDrive
import PropagationMatrix

/-!
# A one-term family attaining the Z defect bound

The singleton support is genuine. Its spectator extension agrees
with the full Pauli drive, so both the weight and the defect are
computed on the same algebra as the propagation bounds.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (i : V)

theorem onSupport_spinDrive (P : V → Prop) [DecidablePred P] (hi : P i) :
    observableDual (onSupport P (spinDrive (⟨i,hi⟩ : {j // P j}))) =
      observableDual (spinDrive i) := by
  rw [observableDual_onSupport _ _ (spinDrive_gkls _)]
  apply LinearMap.ext
  intro O
  apply (relabelBlock (supportSplit P)).injective
  ext ⟨s,a⟩ ⟨t,b⟩
  have h := onSupport_sector P (observableDual (spinDrive (⟨i,hi⟩ : {j // P j}))) O s t
  refine (congrArg (fun M => M a b) h).trans ?_
  rw [spinDrive_entry, relabelBlock_apply, spinDrive_entry, exteriorSector_apply,
    exteriorSector_apply, relabelBlock_apply, relabelBlock_apply, split_flip_inside_symm P i hi,
    split_flip_inside_symm P i hi]

def driveSupport (i : V) (_ : Unit) (j : V) : Prop := j = i

instance driveDecidable (i : V) (a : Unit) : DecidablePred (driveSupport i a) :=
  fun j => inferInstanceAs (Decidable (j = i))

def driveK (i : V) (a : Unit) : EndBlock (Spin {j // driveSupport i a j}) :=
  spinDrive (⟨i,rfl⟩ : {j // driveSupport i a j})

theorem drive_gkls (a : Unit) : IsGKLS (driveK i a) := spinDrive_gkls _

theorem drive_dual (a : Unit) :
    observableDual (onSupport (driveSupport i a) (driveK i a)) =
      observableDual (spinDrive i) :=
  onSupport_spinDrive i (driveSupport i a) (show driveSupport i a i from rfl)

theorem drive_norm (a : Unit) : perturbWeight (driveSupport i) (driveK i) a = 2 := by
  rw [perturbWeight, drive_dual, spinDrive_norm]

theorem drive_weight : WeightBound (driveSupport i) (perturbWeight (driveSupport i) (driveK i)) 2 := by
  intro j
  have hs : Finset.univ.filter (driveSupport i ()) = {i} := by
    ext k
    simp [driveSupport]
  simp only [siteLoad, Fintype.sum_unique, drive_norm, show (default : Unit) = () from rfl, hs,
    Finset.card_singleton, Nat.cast_one, one_mul]
  split <;> norm_num

theorem drive_attains :
    ‖spinDefect (observableDual (onSupport (driveSupport i ()) (driveK i ()))) i true (spinZ i)‖ =
      4 := by
  rw [drive_dual, spinDrive_attains]

end
end IsingStability.Stopped
