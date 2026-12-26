import TriForce

/-! # A saturating vector has nonzero mass in every occupied sector -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {V W : Type} [DecidableEq W] {p : V → W} {s : Finset W} {f : V ≃ V}

def sectionAt (p : V → W) (v : V → ℂ) (k : W) (x : V) := if p x = k then v x else 0

theorem cen_eq (v : V → ℂ) (k : W) :
    cen p s v k = sectionAt p v k - (s.card:ℝ)⁻¹ • v := by
  funext i
  simp only [cen,zeroBathWeight,sub_smul,ite_smul,one_smul,zero_smul,Pi.sub_apply,
    Pi.smul_apply,sectionAt]

variable [Fintype V] {H : Block V} {v : V → ℂ}

theorem Saturates.push (he : Saturates p s f H v) (k : W) (hk : k ∈ s) :
    H.mulVec (sectionAt p v k) + sectionAt p v k = (2*(s.card:ℝ)⁻¹) • v := by
  have h := he.centred k hk
  rw [cen_eq,Matrix.mulVec_sub,Matrix.mulVec_smul,he.pos] at h
  rw [sub_eq_iff_eq_add.mp h]
  module

theorem Saturates.nonzero (he : Saturates p s f H v) (k : W) (hk : k ∈ s) :
    ∃ x, p x = k ∧ v x ≠ 0 := by
  by_contra! h
  have hz : sectionAt p v k = 0 := by
    funext i
    by_cases he' : p i = k
    · simp [sectionAt,he',h i he']
    simp [sectionAt,he']
  have ht := he.push k hk
  rw [hz,Matrix.mulVec_zero,zero_add] at ht
  have hd : 0 < s.card := Finset.card_pos.mpr ⟨k,hk⟩
  have hv := (smul_eq_zero.mp ht.symm).resolve_left (by positivity)
  have hu := he.unit
  rw [mass,pureBlock_trace,hv] at hu
  simp at hu

abbrev pairLabel (p : V → W) (x : Bool × V) := p x.2
abbrev pairFlip (f : V ≃ V) := Equiv.prodCongr (Equiv.refl Bool) f

theorem pair_slice (A : Block (Bool × V)) (hd : ∀ b i j, A (b,i) (b,j) = 0)
    (x : V) (hx : ∀ i, p i = p x → i = x)
    (w : Bool × V → ℂ) (b : Bool) (i : V) :
    A.mulVec (sectionAt (pairLabel p) w (p x)) (b,i) = A (b,i) (!b,x) * w (!b,x) := by
  classical
  have ht (j : V) : p j = p x ↔ j = x := ⟨hx j,by rintro rfl; rfl⟩
  cases b <;> simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sectionAt,
    pairLabel,ht,hd,mul_ite]

theorem rigid_slice {A : Block (Bool × V)} (hd : ∀ b i j, A (b,i) (b,j) = 0)
    {w : Bool × V → ℂ} (he : Saturates (pairLabel p) s (pairFlip f) A w)
    (x : V) (hx : ∀ i, p i = p x → i = x) (hk : p x ∈ s)
    (b : Bool) (i : V) :
    A (b,i) (!b,x) * w (!b,f x) = -(if p i = p x then w (b,f i) else 0) := by
  exact (pair_slice (p := p) A hd x hx (fun j => w (pairFlip f j)) b i).symm.trans
    (congrFun (he.flipped (p x) hk) (b,i))

end Triangle
end
end IsingStability.Stopped
