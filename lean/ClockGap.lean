import ClockMarginal
import ClockMismatch

/-! # From the four runs on one clock to a comparison of semigroups. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B V : Type} [DecidableEq A] [DecidableEq B] [Fintype V]
    (e : A ↪ V) (f : B ↪ V) (s : Finset ℝ) (p : A → Spin A → ℝ)
    (q : B → Spin B → ℝ) (φ : A → B)

theorem clock_event_gap (w : Toss V s → ℝ) (hw : ∀ t, 0 ≤ w t) (n : ℕ) (x : A) :
    |wordEvent w n (clockDiff e s p x) - wordEvent w n (clockDiff f s q (φ x))| ≤
    wordEvent w n (clockMismatch e f s p q φ x) := by
  have hh (a : Fin n → Toss V s) (h : ¬clockMismatch e f s p q φ x a) :
      clockDiff e s p x a ↔ clockDiff f s q (φ x) a := by
    have hv (b : Bool) : clockRun e s p a b x = clockRun f s q a b (φ x) :=
      by_contra fun hn => h ⟨b,hn⟩
    unfold clockDiff
    rw [hv,hv]
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_iff_le_add]
    refine (wordEvent_mono w hw ?_).trans (wordEvent_union w hw _ _)
    intro a ha
    exact or_iff_not_imp_left.mpr fun h => (hh a h).mp ha
  · rw [sub_le_iff_le_add]
    refine (wordEvent_mono w hw ?_).trans (wordEvent_union w hw _ _)
    intro a ha
    exact or_iff_not_imp_left.mpr fun h => (hh a h).mpr ha

variable [Fintype A] [Fintype B]

theorem heatGap_compare
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i σ, p i σ ∈ s) (hq : ∀ i τ, q i τ ∈ s)
    (hmp : ∀ i, Monotone (p i)) (hmq : ∀ i, Monotone (q i))
    (N : A → Finset A) (depth : A → ℕ) (d R : ℕ) (hd : 0 < d) (hR : 1 ≤ R)
    (hdegree : ∀ x, (N x).card ≤ 2*d)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (he : ∀ x, depth x < R → e x = f (φ x))
    (hl : ∀ x, depth x < R → ∀ σ τ, (∀ y ∈ N x, σ y = τ (φ y)) → p x σ = q (φ x) τ)
    (x : A) (hx : depth x = 0) (T : ℝ) (hT : 0 ≤ T) :
    |heatGap p T x - heatGap q T (φ x)| ≤ speedTerm d R T / (↑(2*d) : ℝ) := by
  have hL := projected_event_limit e s p hs h1 hp hmp T hT x
  have hR' := projected_event_limit f s q hs h1 hq hmq T hT (φ x)
  refine le_of_tendsto (hL.sub hR').abs ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hδ : 0 ≤ T/n := by positivity
  have hw := tossMass_nonneg V s hs hδ hn.2.1
  have hb := mismatch_binomial e f s p q φ hs h1 _ hδ hn.2.1 N depth (2*d) R
    hdegree hstep he hl n R x (by omega)
  obtain ⟨ℓ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  exact (clock_event_gap e f s p q φ _ hw n x).trans (hb.trans (speedBin_back_le d n ℓ T hT hd))

end
end IsingStability.Stopped

