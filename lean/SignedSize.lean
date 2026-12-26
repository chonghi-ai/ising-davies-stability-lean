import TraceSize

/-! # Attained induced and diamond sizes of a signed Davies site -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


variable {V : Type} [Fintype V] [DecidableEq V]
  (f : V ≃ V) (s : V → Bool) (ω : V → ℝ)
section
variable (q : ℝ → ℝ) (hf : Function.Involutive f) (hs : ∀ i, s (f i) = !s i)
  (i : V) (b : ℝ) (hb : 0 ≤ b) (hr : ∀ j, |q (ω j)| ≤ b/2)
  (hi : |q (ω i)| = b/2)
include hf hs hb hr hi

theorem signedSite_norm :
    IsGreatest (traceBall (siteOp f s ω q 0)) b ∧
    IsGreatest (diamondBall (siteOp f s ω q 0)) b := by
  constructor
  · refine ⟨⟨pointInput i,(pointInput_norm i).le,
      signedSite_attains f s ω q hf hs i b hb hr hi⟩,?_⟩
    rintro _ ⟨M,hm,rfl⟩
    exact (signedSite_trace f s ω q hf hs b hb hr M).trans (mul_le_of_le_one_right hb hm)
  refine ⟨⟨Unit,inferInstance,inferInstance,pointInput ((),i),(pointInput_norm _).le,?_⟩,?_⟩
  · rw [signedSite_amp]
    refine signedSite_attains ((Equiv.refl Unit).prodCongr f) (s ∘ Prod.snd)
      (ω ∘ Prod.snd) q ?_ (fun j => hs j.2) ((),i) b hb (fun j => hr j.2) hi
    exact fun j => Prod.ext rfl (hf j.2)
  rintro _ ⟨A,ha,hA,M,hm,rfl⟩
  exact (signedSite_complete f s ω q hf hs b hb hr A M).trans (mul_le_of_le_one_right hb hm)

theorem signedSite_dual_size :
    inducedNorm (observableDual (siteOp f s ω q 0)) = b := by
  apply le_antisymm
  · refine inducedNorm_le _ _ hb ?_
    intro O
    rw [observableDual_site f s ω q 0 hf hs]
    exact signedSite_op f s ω q hf hs b hb hr O
  have hu := traceNorm_test_opNorm (pointInput i) (observableDual (siteOp f s ω q 0) (pauliZ s))
  rw [pointInput_norm,mul_one,pointInput,matrixTrace_single_mul,observableDual_apply] at hu
  have hv := (inducedNorm_bound (observableDual (siteOp f s ω q 0)) (pauliZ s)).trans
    (mul_le_of_le_one_right (inducedNorm_nonneg _) (signedSite_pauliZ s))
  have ht := signedSite_test f s ω q hf hs i
  rw [pointInput,hi] at ht
  exact (show b ≤ _ by linarith only [ht] : b ≤
    ‖matrixTrace V (siteOp f s ω q 0 (Matrix.single i i 1) * pauliZ s)‖).trans (hu.trans hv)
end

end
end IsingStability.Stopped
