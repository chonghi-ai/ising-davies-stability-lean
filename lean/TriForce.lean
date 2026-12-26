import TriPair

/-! # Saturating the label bound forces three families of eigenvector identities -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {V W : Type} [DecidableEq W] (p : V → W) (s : Finset W) (f : V ≃ V)

def cap (s : Finset W) (a b : ℝ) := (1-a*(s.card : ℝ)⁻¹) + a*(1-(s.card : ℝ)⁻¹) + b

variable [Fintype V]

structure Saturates (p : V → W) (s : Finset W) (f : V ≃ V) (H : Block V) (v : V → ℂ) : Prop where
  unit : mass v = 1
  pos : H.mulVec v = v
  centred : ∀ k ∈ s, H.mulVec (cen p s v k) = -cen p s v k
  flipped : ∀ k ∈ s, H.mulVec (rot p f v k) = -rot p f v k

variable [DecidableEq V]

theorem force (hp : ∀ x, p x ∈ s) (hf : Function.Involutive f)
    (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-a*(s.card : ℝ)⁻¹)
    (H : Block V) (hH : ‖H‖ ≤ 1) (v : V → ℂ) (hv : mass v = 1)
    (he : cap s a b ≤ test (delta p s f a b H) v) :
    Saturates p s f H v := by
  rw [cap,delta_test p s f hp hf hl] at he
  have hn : ‖-H‖ ≤ 1 := by rwa [norm_neg]
  have hcam := cen_mass p s hp v
  have hrom := rot_mass p s f hp v
  rw [hv,mul_one] at hcam
  rw [hv] at hrom
  have h0 := test_le hH v
  have h1 := Finset.sum_le_sum (s := s) (fun i _ => test_le hn (cen p s v i))
  have h2 := Finset.sum_le_sum (s := s) (fun i _ => test_le hn (rot p f v i))
  have h0' := mul_le_mul_of_nonneg_left h0 hc.le
  have h1' := mul_le_mul_of_nonneg_left h1 ha.le
  have h2' := mul_le_mul_of_nonneg_left h2 hb.le
  rw [hv,mul_one] at h0'
  rw [hcam] at h1'
  rw [hrom,mul_one] at h2'
  refine ⟨hv,test_eq hH (le_antisymm h0 ?_),sat_neg hH s _ (le_antisymm h1 ?_),
    sat_neg hH s _ (le_antisymm h2 ?_)⟩
  · apply le_of_mul_le_mul_left _ hc
    rw [hv,mul_one]
    linarith only [he,h1',h2']
  · apply le_of_mul_le_mul_left _ ha
    rw [hcam]
    linarith only [he,h0',h2']
  · apply le_of_mul_le_mul_left _ hb
    rw [hrom,mul_one]
    linarith only [he,h0',h1']

theorem force_signed [Nonempty V] (hp : ∀ x, p x ∈ s) (hf : Function.Involutive f)
    (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-a*(s.card : ℝ)⁻¹)
    (H : Block V) (hH : ‖H‖ ≤ 1) (hD : (delta p s f a b H).IsHermitian)
    (he : cap s a b ≤ ‖delta p s f a b H‖) :
    ∃ v : V → ℂ, Saturates p s f H v ∨ Saturates p s f (-H) v := by
  obtain ⟨v,hv,ht⟩ := pos_test _ hD
  refine ⟨v,?_⟩
  rcases ht with ht|ht
  · exact Or.inl (force p s f hp hf hl a b ha hb hc H hH v hv (ht.symm ▸ he))
  · refine Or.inr (force p s f hp hf hl a b ha hb hc (-H) (by rwa [norm_neg]) v hv ?_)
    rwa [delta_neg,test_neg,ht,neg_neg]

end Triangle
end
end IsingStability.Stopped
