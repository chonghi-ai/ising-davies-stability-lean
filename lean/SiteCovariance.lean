import SiteLocality

/-!
# The dephasing term does not contribute to the Pauli commutator

At the level of conjugations, every single-site Pauli commutes
with the dephasing channel. The commutator driving propagation
therefore has exactly the same value for all dephasing rates.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

theorem torusSiteGen_split (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) O =
      observableDual (torusSiteGen J h β 0 i) O + κ • (spinAd i true O - O) := by
  rw [torusSiteGen_dual, torusSiteGen_dual]
  simp only [heisenbergSite, zero_smul, add_zero]
  rfl

theorem torusSiteGen_defect (k : TorusSite d L) (z : Bool)
    (O : Block (Spin (TorusSite d L))) :
    spinAd k z (observableDual (torusSiteGen J h β κ i) O) -
      observableDual (torusSiteGen J h β κ i) (spinAd k z O) =
    spinAd k z (observableDual (torusSiteGen J h β 0 i) O) -
      observableDual (torusSiteGen J h β 0 i) (spinAd k z O) := by
  rw [torusSiteGen_split J h β κ i O, torusSiteGen_split J h β κ i (spinAd k z O),
    map_add, map_smul, map_sub, spinAd_comm k z i true]
  abel

end
end IsingStability.Stopped
