import ZeroBathWitnessLower

/-! # Exact diamond norm for an arbitrary number of occupied spin-field labels -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

theorem zeroBath_choose :
    ∃ r : ↥(zeroBathLabels J h i) → Spin (TorusSite d L),
      Function.Injective (zeroBathLabel J h i ∘ r) := by
  have hw (a : ↥(zeroBathLabels J h i)) : ∃ σ, zeroBathLabel J h i σ = a.val := by
    obtain ⟨σ,_,hσ⟩ := Finset.mem_image.mp a.property
    exact ⟨σ,hσ⟩
  choose r hr using hw
  exact ⟨r,fun a b he => Subtype.ext ((hr a).symm.trans (he.trans (hr b)))⟩

theorem zeroBath_attains (t : ℝ) (ht : 0 ≤ t) :
    let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    ∃ ρ : Block (↥(zeroBathLabels J h i) × Spin (TorusSite d L)),
      IsState ρ ∧ ρ * ρ = ρ ∧
      traceNorm (amp _ (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) ρ) =
        2*a-(2*a-a^2)/m := by
  let A := ↥(zeroBathLabels J h i)
  let _ : Nonempty A := ⟨⟨_,zeroBathLabels_mem J h i (fun _ => true)⟩⟩
  obtain ⟨r,hr⟩ := zeroBath_choose J h i
  have hs := zeroBathState_state r
  refine ⟨zeroBathState r,hs,zeroBathState_sq r,le_antisymm ?_ ?_⟩
  · have hu := zeroBath_finite J h i t ht A (zeroBathState r)
    dsimp only at hu
    rw [traceNorm_state _ hs,mul_one] at hu
    exact hu
  have hl := zeroBath_witness_lower J h i r hr t
  dsimp only at hl
  rw [Fintype.card_coe] at hl
  exact hl

theorem zeroBath_diamond_max (t : ℝ) (ht : 0 ≤ t) :
    let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    IsGreatest (diamondBall (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i))
      (2*a-(2*a-a^2)/m) := by
  obtain ⟨ρ,hs,_,he⟩ := zeroBath_attains J h i t ht
  refine ⟨⟨_,inferInstance,inferInstance,ρ,(traceNorm_state _ hs).le,he⟩,?_⟩
  rintro _ ⟨A,ha,heq,M,hm,rfl⟩
  exact (zeroBath_finite J h i t ht A M).trans (mul_le_of_le_one_right
    ((traceNorm_nonneg _).trans_eq he) hm)

theorem zeroBath_diamond_exact (t : ℝ) (ht : 0 ≤ t) :
    let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) =
      2*a-(2*a-a^2)/m := (zeroBath_diamond_max J h i t ht).csSup_eq

end
end IsingStability.Stopped
