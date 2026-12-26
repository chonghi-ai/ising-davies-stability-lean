import TorusTrace
import SharpTelescope

open IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
set_option pp.proofs false

#print diffFin
#print xOsc
#print deltaX
#print siteX
#print pinchBall
#print marginalGap
#print traceEnd
#print traceLive
#print traceOut
#print flowDual
#print ExitCost
#print coreWeight
#print liveBudget
#print flipResponse
#print CenterTraceBounds
#check flipList_eq_iff
#check flip_telescope
#check psd_trace_mul_bound
#check cqTest_flip_sub
#check cqTest_pair_bound
#check xOsc_pinch_le
#check physical_xOsc
#check trace_telescope_indexed
#check block_trace_telescope
#check one_le_telescope_coefficient
#check sharpPair_eq
#check discrepancy_weight
#check survivor_pinch_bound
#check exit_mass_telescope
#check flowDual_eq_exp
#check traceOut_hasIntegral
#check stopped_trace_identity
#check traceOut_min_bound
#check integrated_telescope
#check exit_cost_of_propagation
#check coreWeight_le_paper
#check flipResponse_eq
#check center_trace_bounds
#check torus_center_trace_bounds

example {C S : Type} [Fintype C] [Fintype S] (x : Label C S) :
    diffFin x x = ∅ := by
  ext i
  simp [mem_diffFin]

example {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] [DecidableEq S]
    (x y : Label C S) : flipList (diffFin x y).toList.reverse x = y := by
  apply (flipList_eq_iff _ (List.nodup_reverse.mpr (Finset.nodup_toList _)) x y).mpr
  ext
  simp

example (x : Label Unit Unit) :
    flipList [.inr (), .inl ()] x = flipList [.inl (), .inr ()] x := by
  apply (flipList_eq_iff _ (by decide) _ _).mpr
  rw [← (flipList_eq_iff [.inl (), .inr ()] (by decide) x _).mp rfl]
  decide

example (y : Full (Spin (Fin 2)) (Spin (Fin 2)) → Block (Fin 2))
    (hy : ∀ z, psd (y z)) (A : Block (Label (Fin 2) (Fin 2) × Fin 2)) :
    ‖matrixTrace _ ((packBlocks (push Prod.fst y) - packBlocks (push Prod.snd y)) * A)‖ ≤
      ∑ z, (matrixTrace _ (y z)).re * ∑ i ∈ diffFin z.1 z.2, xOsc i A :=
  block_trace_telescope y hy A

example {C S W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq W]
    (x y : Label C S) (A : Block (Label C S × W)) :
    ‖cqTest A (atom x (0 : Block W)) - cqTest A (atom y 0)‖ ≤ 0 := by
  simp

example : marginalGap (push Prod.fst sharpPair) (push Prod.snd sharpPair) sharpZ = 2 := by
  rw [marginalGap_eq, sharpPair_lhs]

example : (∑ z, (matrixTrace _ (sharpPair z)).re * ∑ i ∈ diffFin z.1 z.2, xOsc i sharpZ) = 2 :=
  sharpPair_rhs

example (c : ℝ) (hc : c < 1) :
    c * (∑ z, (matrixTrace _ (sharpPair z)).re * ∑ i ∈ diffFin z.1 z.2, xOsc i sharpZ) <
      marginalGap (push Prod.fst sharpPair) (push Prod.snd sharpPair) sharpZ := by
  rw [marginalGap_eq]
  exact lt_of_not_ge fun h => (not_le_of_gt hc) (sharpPair_optimal c h)

example : coreWeight 2 4 0 0 0 = 0 := by
  norm_num [coreWeight, speedTerm, halfLayer]
example : coreWeight 2 4 1 0 2 = 1 := by
  norm_num [coreWeight, speedTerm, halfLayer, Nat.factorial]
example : coreWeight 2 4 1 2 0 = 1 := by
  norm_num [coreWeight, speedTerm, halfLayer]
example : coreWeight 1 6 1 0 4 = 2/3 := by
  norm_num [coreWeight, speedTerm, Nat.factorial]

section Cut
variable (j : TorusSite 1 11)
  (η : Label (CoreAt (torusDepth j) 4) (LayersAt (torusDepth j) 4))
  (ρ : Block (Spin (ExteriorAt (torusDepth j) 4))) (hρ : psd ρ) (ht : matrixTrace _ ρ = 1)
#check torus_center_trace_bounds (b := 13) (by decide : 0 < 1) j 4 (by decide)
  (by decide) (by decide) 1 0 1 0 0 (fun (_ : Empty) _ => False) (fun u => u.elim)
  (by norm_num) (by norm_num) le_rfl le_rfl (fun u => u.elim) (3/16) (by norm_num) η ρ hρ ht
end Cut

example {U : Type} [Fintype U] [DecidableEq U] (M : Matrix U U ℂ)
    (hM : psd M) (A : Matrix U U ℂ) (ht : matrixTrace U M = 1) :
    ‖matrixTrace U (M * A)‖ ≤ ‖A‖ := by
  simpa only [ht, Complex.one_re, one_mul] using psd_trace_mul_bound M A hM

example {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (M : Matrix U U ℂ) (hM : psd M) :
    ‖matrixTrace U (M * 1)‖ = (matrixTrace U M).re * ‖(1 : Matrix U U ℂ)‖ := by
  have ht : ‖matrixTrace U M‖ = (matrixTrace U M).re := by
    have h : ((matrixTrace U M).re : ℂ) = matrixTrace U M := by
      exact Complex.ext rfl (psd_trace_im hM).symm
    calc
      ‖matrixTrace U M‖ = ‖((matrixTrace U M).re : ℂ)‖ := congrArg norm h.symm
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psd_trace_nonneg hM)]
  rw [Matrix.mul_one, norm_one, mul_one, ht]

example (A : Block (Fin 2 × Fin 3)) :
    ‖packBlocks (readBlocks A)‖ ≤ ‖A‖ :=
  pack_read_norm_le A

example (A : Block (Fin 2 × Fin 3)) :
    let X := pauliX ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin 3)))
    ‖X * packBlocks (readBlocks A) * X - packBlocks (readBlocks A)‖ ≤ ‖X * A * X - A‖ :=
  pauliX_pinched_norm_le _ (Equiv.swap_apply_self _ _) _

