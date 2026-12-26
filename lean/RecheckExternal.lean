import RecheckVolterra

/-! # Extracting MRSCTInput from the finite-system version of B.8 -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical


/-- External single-system estimate (B.8 using (256)--(257) with the local coefficient).
No uniform constants, stationary existence, or uniqueness are included. -/
def MRSCTFinite : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : Type) [Fintype A]
    (R : V → V → Prop) [∀ i, DecidablePred (R i)]
    (P : A → V → Prop) [∀ j, DecidablePred (P j)]
    (D E : V → EndBlock (Spin V)) (F : A → EndBlock (Spin V))
    (a r : ℕ) (T B S : ℝ), 0 < a → a ≤ r → 0 < T → 0 ≤ B → 0 ≤ S →
    4*T*(a:ℝ)^2*r*S < 1/2 → LocalCover R P D E F a r T B S →
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 4*(a:ℝ)^2*r*S ∧
      VolterraAt ((∑ i, E i) + ∑ j, F j) (Fintype.card V) T b

variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [Fintype A]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem LocalCover.target_gkls (hc : LocalCover R P D E F a r T B S) :
    IsGKLS ((∑ i, E i) + ∑ j, F j) := by
  apply IsGKLS.add
  · apply IsGKLS.sum
    intro i _
    obtain ⟨K,hK,he⟩ := hc.newSite i
    rw [he]
    exact onSupport_gkls (R i) hK
  apply IsGKLS.sum
  intro j _
  obtain ⟨K,hK,he⟩ := hc.extra j
  rw [he]
  exact onSupport_gkls (P j) hK

theorem MRSCTFinite.explicit [Nonempty V] (ext : MRSCTFinite)
    (ha : 0 < a) (har : a ≤ r) (ht : 0 < T) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (δ : ℝ) (hδ : 0 < δ) (h : 4*T*(a:ℝ)^2*r*S ≤ 1/2-δ)
    (hc : LocalCover R P D E F a r T B S) :
    ExponentialMixing ((∑ i, E i) + ∑ j, F j)
      (volterraEnvelope δ * Fintype.card V) (δ/(2*T)) := by
  obtain ⟨b,hb',hu,hv⟩ := ext V A R P D E F a r T B S ha har ht hb hs
    (h.trans_lt (sub_lt_self _ hδ)) hc
  refine volterra_exponential _ hc.target_gkls _ T b δ ht hb' hδ ?_ hv
  refine (mul_le_mul_of_nonneg_right hu ht.le).trans ?_
  convert h using 1
  ring

theorem MRSCTFinite.uniform (ext : MRSCTFinite) : MRSCTInput := by
  intro a₀ r₀ T₀ B₀ S₀ δ ha hr ht hb hs hδ h
  refine ⟨volterraEnvelope δ,δ/(2*T₀),by unfold volterraEnvelope; positivity,by positivity,?_⟩
  intro V _ _ _ A _ R _ P _ D E F hc
  exact ext.explicit ha hr ht hb hs δ hδ h hc

end
end IsingStability.Stopped
