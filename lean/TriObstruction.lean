import TriSupport

/-! # One singleton spin-field sector obstructs unamplified equality -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {V W : Type} [DecidableEq W] (p : V → W) (s : Finset W) (f : V ≃ V)

theorem lift_delta (a b : ℝ) (H : Block V) :
    hermitianLift (delta p s f a b H) =
      delta (pairLabel p) s (pairFlip f) a b (hermitianLift H) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  cases u <;> cases v <;>
    simp [hermitianLift,delta,zeroBathRemainder_apply,turn,pairLabel,pairFlip,
      zeroBathWeight_symm s (p j) (p i),show p j = p i ↔ p i = p j from eq_comm]

variable [Fintype V]

/-- The flipped slice at x has two nonzero components. Hence both off-site
entries in the x-columns of the dilation vanish, contradicting the centred
eigenvector identity at the flipped site. -/
theorem singleton_impossible (hp : ∀ x, p x ∈ s)
    (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (x : V) (hx : ∀ i, p i = p x → i = x) (hn : p (f x) ≠ p x)
    (A : Block (Bool × V)) (hd : ∀ b i j, A (b,i) (b,j) = 0) (w : Bool × V → ℂ) :
    ¬Saturates (pairLabel p) s (pairFlip f) A w := by
  intro hs
  obtain ⟨⟨b,y⟩,hy,hw⟩ := hs.nonzero (p (f x)) (hp _)
  obtain ⟨z,rfl⟩ := f.surjective y
  have hz := hx z ((hl z x).mp hy)
  subst z
  have h1 := rigid_slice hd hs x hx (hp _) b x
  rw [ite_eq_left rfl] at h1
  have hn' : w (!b, f x) ≠ 0 := by
    intro h
    rw [h,mul_zero] at h1
    exact hw (neg_eq_zero.mp h1.symm)
  have h2 := rigid_slice hd hs x hx (hp _) b (f x)
  rw [ite_eq_right hn,neg_zero] at h2
  have hz := (mul_eq_zero.mp h2).resolve_right hn'
  have he := congrFun (hs.push (p x) (hp x)) (b,f x)
  rw [Pi.add_apply, pair_slice A hd x hx w b (f x),hz,zero_mul,zero_add,Pi.smul_apply] at he
  have ht : sectionAt (pairLabel p) w (p x) (b,f x) = 0 := ite_eq_right hn
  rw [ht] at he
  have hc : 0 < s.card := Finset.card_pos.mpr ⟨_,hp x⟩
  exact hw ((smul_eq_zero.mp he.symm).resolve_left (by positivity))

variable [DecidableEq V]

theorem strict_norm (hp : ∀ x, p x ∈ s) (hf : Function.Involutive f)
    (hl : ∀ i j, p (f i) = p (f j) ↔ p i = p j)
    (x : V) (hx : ∀ i, p i = p x → i = x) (hn : p (f x) ≠ p x)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-a*(s.card : ℝ)⁻¹)
    (H : Block V) (hH : ‖H‖ ≤ 1) : ‖delta p s f a b H‖ < cap s a b := by
  let _ : Nonempty V := ⟨x⟩
  by_contra! he
  rw [← hermitianLift_norm, lift_delta] at he
  have hD := hermitianLift_hermitian (delta p s f a b H)
  rw [lift_delta] at hD
  have hfi : Function.Involutive (pairFlip f) := by
    rintro ⟨b',i⟩
    exact Prod.ext rfl (hf i)
  have hhp : ‖hermitianLift H‖ ≤ 1 := (hermitianLift_norm H).trans_le hH
  obtain ⟨w,hw⟩ := force_signed (pairLabel p) s (pairFlip f) (fun j => hp j.2)
    hfi (fun i j => hl i.2 j.2) a b ha hb hc _ hhp hD he
  rcases hw with h|h
  · exact singleton_impossible p s f hp hl x hx hn _ (by simp [hermitianLift]) w h
  · exact singleton_impossible p s f hp hl x hx hn _ (by simp [hermitianLift]) w h

end Triangle
end
end IsingStability.Stopped
