import CoverInstance

/-! # A common exponential rate and prefactor for all sides and all admissible terms -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


def CoverMixing (d k : ℕ) (J h β ε ν : ℝ) : Prop :=
  ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ L : ℕ, 3 ≤ L →
    ∀ (A : Type) [Fintype A] (P : A → TorusSite d L → Prop)
      (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)],
      (∀ a, IsGKLS (K a)) → (∀ j, (Finset.univ.filter (P j)).card ≤ k) →
      StrengthBound P (perturbWeight P K) ν →
      ExponentialMixing (familyGen J h β 0 ε P K Finset.univ) (C * ((L^d : ℕ) : ℝ)) c

theorem cover_apply (ext : MRSCTInput) (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (T : ℝ) (ht : 0 < T) (hs : coverHalf d T)
    (hc : 4*T*(↑(2*d+1):ℝ)^2*↑(max (2*d+1) k)*coverBudget d J h β ε ν < 1/2) :
    CoverMixing d k J h β ε ν := by
  obtain ⟨C,c,hC,hc',hu⟩ := ext.strict (2*d+1) (max (2*d+1) k) T (coverCeiling d ε ν) _
    (by omega) (le_max_left _ _) ht (by unfold coverCeiling; positivity)
    (coverBudget_nonneg d J h β ε ν hj.le hb he hn) hc
  refine ⟨C,c,hC,hc',?_⟩
  intro L hl A inst P K instK hK hk hw
  let _ : NeZero L := ⟨by omega⟩
  have hu' := hu (TorusSite d L) A (fun j i => i ∈ closedNbr j) P _ _ _
    (cover_instance P K J h β ε ν hl hb he hK hw hj hn k hk T ht.le hs)
  rw [torusSite_card] at hu'
  rw [familyGen,Finset.smul_sum]
  exact hu'

end
end IsingStability.Stopped
