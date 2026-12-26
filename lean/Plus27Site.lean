import SlabGeoBoxLaw
import Free26Shell

/-! # One-site plus expectations on the intrinsic box -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d m n N : ℕ}

def sitePlus (J β : ℝ) (i : slabBox d m) : ℝ :=
  ∑ x, slabBoxBoltzmann J β true x * spinObs i x

theorem sitePlus_centre (d n : ℕ) (J β : ℝ) :
    sitePlus J β (slabBoxCentre d n) = boxPlus d J β n :=
  slabBoxMagnetisation_eq d J β (n := n) (N := 2*n+5) le_rfl true

theorem sitePlus_eq (J β : ℝ) (hN : 2*n+5 ≤ N) (i : slabBox d n) :
    sitePlus J β i = thinMean J (2*J) β (slabCore d N n) (slabSide true)
      (slabBoxEquiv d hN i) := by
  rw [sitePlus,← (slabBoxRead d hN).sum_comp,thinMean]
  apply Finset.sum_congr rfl
  intro x _
  rw [slabBoxBoltzmann_eq J β hN]
  rfl

end Susc.Free.SL
end
end IsingStability.Stopped
