import TriSite

/-! # Ancilla dimension one is insufficient, and every dimension at least two works -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)

theorem plain_iff (hd : 1 ≤ d) (hl : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    traceSize (errorMap J h i t) = diamondSize (errorMap J h i t) ↔
    d ≠ 1 ∨ L ≠ 3 ∨ J = 0 := by
  constructor
  · intro he
    by_contra! ho
    obtain ⟨rfl,rfl,hJ⟩ := ho
    exact (strict_size J h i hJ t ht).ne he
  · intro ho
    exact zeroBath_plain_trace J h i (zeroBath_no_extra J h i hd hl ho) t ht

theorem all_times_iff (hd : 1 ≤ d) (hl : 3 ≤ L) :
    zeroBathPlain J h i ↔ d ≠ 1 ∨ L ≠ 3 ∨ J = 0 :=
  ⟨fun he => (plain_iff J h i hd hl 0 le_rfl).mp (zeroBath_plain_trace J h i he 0 le_rfl),
    zeroBath_no_extra J h i hd hl⟩

variable (A : Type) [Fintype A] [DecidableEq A]

theorem two_tags (hc : 2 ≤ Fintype.card A) :
    ∃ ρ : Block (A × Spin (TorusSite d L)), IsState ρ ∧ ρ * ρ = ρ ∧
      ∀ t : ℝ, 0 ≤ t →
        traceNorm (amp A (errorMap J h i t) ρ) = diamondSize (errorMap J h i t) := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool ≤ Fintype.card A by simpa)
  let _ : Nonempty A := ⟨g false⟩
  let B := ↥(zeroBathLabels J h i)
  let _ : Nonempty B := ⟨⟨_,zeroBathLabels_mem J h i (fun _ => true)⟩⟩
  obtain ⟨f,hf'⟩ := zeroBath_choose J h i
  let u : B → A × Spin (TorusSite d L) := fun b => (g (f b i), f b)
  have hl' : Function.Injective (fun b => zeroBathLabel J h i (u b).2) := hf'
  have hu : ∀ b, ((u b).1,fullFlip i (u b).2) ∉ Set.range u := by
    rintro b ⟨a,hab⟩
    have h1 : f a i = f b i := g.injective (congrArg Prod.fst hab)
    have h2 : f a = fullFlip i (f b) := congrArg Prod.snd hab
    rw [h2] at h1
    simp [fullFlip] at h1
  have hs := tagged_exact J h i u hl' hu (Fintype.card_coe _)
  exact ⟨flatState u,(hs 0 le_rfl).1,(hs 0 le_rfl).2.1,fun t ht => (hs t ht).2.2⟩

def dropTag (V : Type) (a : A) [Subsingleton A] : A × V ≃ V where
  toFun := Prod.snd
  invFun v := (a,v)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

variable (j : TorusSite 1 3) (hJ : J ≠ 0)
include hJ

theorem too_small (hc : Fintype.card A ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ C < diamondSize (errorMap J h j t) ∧
      ∀ M, traceNorm (amp A (errorMap J h j t) M) ≤ C * traceNorm M := by
  obtain ⟨C,h0,hc',hm⟩ := strict_all J h j hJ t ht
  refine ⟨C,h0,hc',fun M => ?_⟩
  cases isEmpty_or_nonempty A with
  | inl hi =>
    have hz : amp A (errorMap J h j t) M = 0 := by ext x; exact isEmptyElim x.1
    rw [hz,traceNorm_zero]
    exact mul_nonneg h0 (traceNorm_nonneg _)
  | inr hw =>
    obtain ⟨a⟩ := hw
    let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hc
    let e := dropTag A (Spin (TorusSite 1 3)) a
    have he : errorMap J h j t (relabelBlock e M) =
        relabelBlock e (amp A (errorMap J h j t) M) := by
      ext x y
      rfl
    have hu := hm (relabelBlock e M)
    rwa [he,traceNorm_relabel,traceNorm_relabel] at hu

end Triangle
end
end IsingStability.Stopped
