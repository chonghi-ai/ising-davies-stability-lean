import RecheckExternal
import AppendixA

/-! # An explicit Ising prefactor and rate from the finite-system comparison -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical


def coverMargin (d k : ℕ) (J h β ε ν : ℝ) : ℝ :=
  1/2 - 4*coverOptTime d*(↑(2*d+1) : ℝ)^2*↑(max (2*d+1) k)*coverBudget d J h β ε ν

theorem coverMargin_pos (d k : ℕ) (J h β ε ν : ℝ) :
    0 < coverMargin d k J h β ε ν ↔ coverOptCriterion d k J h β ε ν := sub_pos

theorem appendix_opt_explicit (ext : MRSCTFinite) (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : coverOptCriterion d k J h β ε ν) :
    let δ := coverMargin d k J h β ε ν
    0 < δ ∧ 0 < δ/(2*coverOptTime d) ∧
    ∀ L : ℕ, 3 ≤ L → ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
      (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
      (∀ a, IsGKLS (K a)) → (∀ j, (Finset.univ.filter (P j)).card ≤ k) →
      StrengthBound P (perturbWeight P K) ν →
      ExponentialMixing (familyGen J h β 0 ε P K Finset.univ)
        (volterraEnvelope δ * ((L^d : ℕ) : ℝ)) (δ/(2*coverOptTime d)) := by
  intro δ
  have hδ : 0 < δ := (coverMargin_pos d k J h β ε ν).mpr hc
  have ht := coverOptTime_pos d
  refine ⟨hδ,by positivity,?_⟩
  intro L hl A inst P K instK hK hk hw
  let _ : NeZero L := ⟨by omega⟩
  have hi := cover_instance P K J h β ε ν hl hb he hK hw hj hn k hk
    (coverOptTime d) ht.le ((coverOptTime_iff d _).mpr le_rfl)
  have hs := ext.explicit (by omega) (le_max_left _ _) ht
    (by unfold coverCeiling; positivity)
    (coverBudget_nonneg d J h β ε ν hj.le hb he hn) δ hδ
    (by unfold δ coverMargin; rw [sub_sub_cancel]) hi
  rw [torusSite_card] at hs
  rw [familyGen,Finset.smul_sum]
  exact hs

end
end IsingStability.Stopped
