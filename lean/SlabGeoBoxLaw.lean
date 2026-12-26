import SlabGeoBoxEnergy
import SlabPlus

/-! # Boltzmann laws on horizontal boxes and the thermodynamic magnetisation -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

open Filter Topology

def slabBoxBoltzmann (J β : ℝ) (b : Bool) : Spin (slabBox d n) → ℝ :=
  bdNormalize (fun x => -β * slabBoxHamiltonian J b x)

def slabBoxRead (d : ℕ) (hN : 2*n+5 ≤ N) :
    Spin ↥(slabCore d N n) ≃ Spin (slabBox d n) where
  toFun x := x ∘ slabBoxEquiv d hN
  invFun y := y ∘ (slabBoxEquiv d hN).symm
  left_inv x := funext fun i => by simp
  right_inv y := funext fun i => by simp

theorem slabBoxBoltzmann_eq (J β : ℝ) (hN : 2*n+5 ≤ N) (b : Bool)
    (x : Spin ↥(slabCore d N n)) :
    frozenGibbs J (2*J) β (slabCore d N n) (slabSide b) x =
      slabBoxBoltzmann J β b (x ∘ slabBoxEquiv d hN) := by
  let I := slabCore d N n
  let τ : Spin (TorusSite (d+1) N) := slabSide b
  let g := bdSiteField J (2*J) I τ
  let y : Spin ↥I := fun _ => false
  let E (z : Spin ↥I) := slabBoxHamiltonian J b (z ∘ slabBoxEquiv d hN)
  have he : frozenGibbs J (2*J) β I τ = bdNormalize (fun z => -β * E z) := by
    refine bd_normalize_shift (fun z => -β * frozenEnergy J (2*J) I τ z) _
      (-β * (frozenEnergy J (2*J) I τ y - E y)) ?_
    intro z
    have hh (w : Spin ↥I) : E w = inducedEnergy J I g w :=
      (slabBoxHamiltonian_eq J hN b w).symm
    rw [hh y,hh z]
    unfold g
    rw [← bd_frozen_energy_shift J (2*J) I τ (by omega) z y]
    ring
  change frozenGibbs J (2*J) β I τ x = _
  rw [he,slabBoxBoltzmann,bdNormalize,bdNormalize,← (slabBoxRead d hN).sum_comp
    (fun z => Real.exp (-β * slabBoxHamiltonian J b z))]
  rfl

def slabBoxMagnetisation (d n : ℕ) (J β : ℝ) (b : Bool) :=
  ∑ x, slabBoxBoltzmann J β b x * spinObs (slabBoxCentre d n) x

theorem slabBoxMagnetisation_eq (d : ℕ) (J β : ℝ) (hN : 2*n+5 ≤ N) (b : Bool) :
    slabBoxMagnetisation d n J β b = slabMag d J β hN b := by
  rw [slabBoxMagnetisation,← (slabBoxRead d hN).sum_comp,slabMag,thinMean]
  apply Finset.sum_congr rfl
  intro x _
  rw [slabBoxBoltzmann_eq J β hN]
  change _ * spinSign (x (slabBoxEquiv d hN (slabBoxCentre d n))) = _
  rw [slabBoxEquiv_centre]
  rfl

theorem slabBoxMagnetisation_tendsto (d : ℕ) (J β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    Tendsto (fun k => slabBoxMagnetisation d k J β true) atTop (𝓝 (slabMStar d J β)) := by
  have he (k : ℕ) : slabBoxMagnetisation d k J β true = boxPlus d J β k :=
    slabBoxMagnetisation_eq d J β (n := k) (N := 2*k+5) le_rfl true
  simp only [he]
  exact slabMStar_limit d J β hJ hb

end
end IsingStability.Stopped
