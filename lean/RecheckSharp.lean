import RecheckTag

/-! # Saturation by flip-separated flat states and a single auxiliary qubit -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)
    {I A : Type} [Fintype I] [Fintype A] (r : I → A × Spin (TorusSite d L))
    (hl : Function.Injective (fun j => zeroBathLabel J h i (r j).2))
    (hf : ∀ j, ((r j).1,fullFlip i (r j).2) ∉ Set.range r)

variable [Nonempty I]

include hl hf in
theorem tagged_expect (t : ℝ) :
    let a := Real.exp (-t/2)
    matrixTrace _ (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) (flatState r) * flatState r) =
      ((a-(a-a^2/2)/Fintype.card I : ℝ):ℂ) := by
  have hi := tagged_injective J h i r hl
  dsimp only
  rw [zeroBath_amp_error,Matrix.smul_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,flatState_proj r hi,map_smul,map_sub,map_add,map_smul,map_smul,
    (flatState_state r hi).2,tagged_flip_expect J h i r hl hf,tagged_pinch_expect J h i r hl]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

include hl hf in
theorem tagged_exact [Nonempty A] [DecidableEq A]
    (hc : Fintype.card I = (zeroBathLabels J h i).card) (t : ℝ) (ht : 0 ≤ t) :
    let D := flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i
    IsState (flatState r) ∧ flatState r * flatState r = flatState r ∧
      traceNorm (amp A D (flatState r)) = diamondSize D := by
  have hi := tagged_injective J h i r hl
  have hs := flatState_state r hi
  have hp := flatState_proj r hi
  dsimp only
  refine ⟨hs,hp,?_⟩
  rw [zeroBath_diamond_exact J h i t ht]
  apply le_antisymm
  · have hu := zeroBath_finite J h i t ht A (flatState r)
    dsimp only at hu
    rw [traceNorm_state _ hs,mul_one] at hu
    exact hu
  · refine le_trans (le_of_eq ?_) (projection_test _ hs hp _
      (zeroBath_error_trace J h i _ _) _ (tagged_expect J h i r hl hf t))
    rw [hc]
    ring

theorem zeroBath_one_qubit :
    ∃ ρ : Block (Bool × Spin (TorusSite d L)), IsState ρ ∧ ρ * ρ = ρ ∧
      ∀ t : ℝ, 0 ≤ t →
      let D := flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i
      traceNorm (amp Bool D ρ) = diamondSize D := by
  let B := ↥(zeroBathLabels J h i)
  let _ : Nonempty B := ⟨⟨_,zeroBathLabels_mem J h i (fun _ => true)⟩⟩
  obtain ⟨f,hf'⟩ := zeroBath_choose J h i
  let u : B → Bool × Spin (TorusSite d L) := fun b => (f b i, f b)
  have hl' : Function.Injective (fun b => zeroBathLabel J h i (u b).2) := hf'
  have hu : ∀ b, ((u b).1,fullFlip i (u b).2) ∉ Set.range u := by
    rintro b ⟨a,hab⟩
    have h1 : f a i = f b i := congrArg Prod.fst hab
    have h2 : f a = fullFlip i (f b) := congrArg Prod.snd hab
    rw [h2] at h1
    simp [fullFlip] at h1
  have hs := tagged_exact J h i u hl' hu (Fintype.card_coe _)
  exact ⟨flatState u,(hs 0 le_rfl).1,(hs 0 le_rfl).2.1,fun t ht => (hs t ht).2.2⟩

end
end IsingStability.Stopped
