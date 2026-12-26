import ZeroBathWitnessEval

/-! # The lower bound from one spin representative per label -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h : ℝ) (i k : TorusSite d L)

variable {A : Type} [Fintype A]
    (r : A → Spin (TorusSite d L)) (hr : Function.Injective (zeroBathLabel J h i ∘ r))

variable [DecidableEq A] [Nonempty A]

omit [DecidableEq A] [Nonempty A] in
theorem zeroBath_error_trace (t : ℝ) (M : Block (A × Spin (TorusSite d L))) :
    matrixTrace _ (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) M) = 0 := by
  obtain ⟨hp,hf⟩ := zeroBath_transfer_trace J h i M
  rw [zeroBath_amp_error,map_smul,map_sub,map_add,map_smul,map_smul,hp,hf]
  module

include hr in
theorem zeroBath_error_expect (t : ℝ) :
    let m := Fintype.card A
    let a := Real.exp (-t/2)
    matrixTrace _ (amp A (fun X => EntryFlow.flow (torusSiteGen J h 0 0 i) t X -
      zeroBathLimit J h i X) (zeroBathState r) * zeroBathState r) =
      ((a-(a-a^2/2)/m : ℝ):ℂ) := by
  dsimp only
  rw [zeroBath_amp_error,Matrix.smul_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,zeroBathState_sq,map_smul,map_sub,map_add,map_smul,map_smul,
    (zeroBathState_state r).2,zeroBath_flip_expect,zeroBath_pinch_expect J h i r hr]
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

include hr in
theorem zeroBath_witness_lower (t : ℝ) :
    let m := Fintype.card A
    let a := Real.exp (-t/2)
    2*a-(2*a-a^2)/m ≤ traceNorm (amp A (fun X =>
      EntryFlow.flow (torusSiteGen J h 0 0 i) t X - zeroBathLimit J h i X) (zeroBathState r)) := by
  refine le_trans (le_of_eq ?_) (zeroBathState_lower r _ (zeroBath_error_trace J h i _ _)
    _ (zeroBath_error_expect J h i r hr t))
  ring

end
end IsingStability.Stopped
