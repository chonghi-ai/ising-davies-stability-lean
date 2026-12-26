import ZeroBathBoundTrace

/-! # All occupied labels and their uniform diamond estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

def zeroBathLabels := Finset.univ.image (zeroBathLabel J h i)

theorem zeroBathLabels_mem (σ : Spin (TorusSite d L)) :
    zeroBathLabel J h i σ ∈ zeroBathLabels J h i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem zeroBathLabels_pos : 0 < (zeroBathLabels J h i).card :=
  Finset.card_pos.mpr ⟨_,zeroBathLabels_mem J h i (fun _ => true)⟩

variable (A : Type) [Fintype A] [DecidableEq A] (M : Block (A × Spin (TorusSite d L)))

theorem zeroBath_amp_remainder :
    let m := (zeroBathLabels J h i).card
    traceNorm (amp A (zeroBathPinch J h i) M - (m:ℝ)⁻¹ • M) ≤
      (1-(m:ℝ)⁻¹) * traceNorm M := by
  let p (x : A × Spin (TorusSite d L)) := zeroBathLabel J h i x.2
  let s := zeroBathLabels J h i
  have hr : amp A (zeroBathPinch J h i) M - (s.card:ℝ)⁻¹ • M = zeroBathRemainder p s M := by
    ext x y
    rw [Matrix.sub_apply,Matrix.smul_apply,amp_apply,zeroBathPinch_apply,
      zeroBathRemainder_apply,zeroBathWeight,sub_smul]
    simp only [p,ampBlock_apply,ite_smul,one_smul,zero_smul]
  dsimp only
  rw [hr]
  exact zeroBathRemainder_trace_bound p s (zeroBathLabels_pos J h i)
    (fun x => zeroBathLabels_mem J h i x.2) M

theorem zeroBath_finite (t : ℝ) (ht : 0 ≤ t) (A : Type) [Fintype A] [DecidableEq A]
    (M : Block (A × Spin (TorusSite d L))) :
    let m := (zeroBathLabels J h i).card
    let a := Real.exp (-t/2)
    traceNorm (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) M) ≤ (2*a-(2*a-a^2)/m) * traceNorm M := by
  dsimp only
  rw [zeroBath_amp_error]
  exact zeroBath_finite_estimate _ (zeroBathLabels_pos J h i) _ _ _
    (zeroBath_amp_remainder J h i A M)
    ((zeroBath_amp_flipped J h i A M).trans_le (zeroBath_amp_pinched J h i A M))
    _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))

end
end IsingStability.Stopped
