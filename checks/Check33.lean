import Lemma21
import LocalSharp
import StoppedComparison
import NumericalRadius

open IsingStability.Stopped Filter Topology
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

#check local_identities
#print LocalIdentities
#check pauli_averaging
#check pauliAverage_sector
#check pauli_average_sharp
#check pauli_average_sharp_hermitian
#check local_map_bound
#check local_map_sharp
#check local_map_sharp_hermitian
#check torusSite_inducedNorm
#check torusSiteGen_defect
#check flow_contraction
#check observableDual_onSupport
#print inducedNorm
#print perturbWeight
#print familyGen
#check familyGen_defect
#check osc_increment
#check backward_comparison
#check flow_propagate
#check common_propagation_bound
#check reduced_propagation_bound
#print PropagationBounds
#check reducedExp_le
#check reducedRate_lt
#check torus_cut_generator
#check torus_cut_evolution
#check cut_common_propagation
#check cut_reduced_propagation
#check stopped_comparison
#check physical_stopped_bounds
#check reduced_stopped_bounds
#check stopped_comparison_improved
#check stopped_short_radius
#check speedTheta_half_short
#check reduced_delta_quarter_short

/- Apply the improved theorem directly at positive time. No bound on the
evolved observable is supplied. The two torus side lengths differ. -/
example (O : Block (Spin (TorusSite 1 11))) (hO : O.IsHermitian) :
    (∑ j, fullX j (torusCutFlow (by decide) 4 1 0 0 0 1
      (fun (_ : Empty) (_ : TorusSite 1 11) => False) (fun a => a.elim)
      j (3/16) (torusPinch j 4 O))) ≤
      5 * (uTorus 1 13 (by decide) 1 0 0 (3/16) + speedTheta 1 1 (3/16)) * totalX O +
      9 * Real.exp (18 * (3/16)) * speedTheta 1 3 (3/16) * totalQ O := by
  have H := stopped_comparison_improved (b := 13) (L := 11) (by decide : 0 < 1)
    4 (by decide) (by decide) (by decide) 1 0 0 0 1
    (fun (_ : Empty) _ => False) (fun a => a.elim)
    (by norm_num) le_rfl le_rfl zero_le_one le_rfl (fun a => a.elim)
    (3/16) (by norm_num) O hO 0 le_rfl (by intro i; simp [siteLoad])
  rw [show boxVol 1 (4-2) = 5 by norm_num [boxVol], show boxVol 1 4 = 9 by norm_num [boxVol],
    show reducedRate 1 0 = 18 by norm_num [reducedRate]] at H
  exact H

/- An arbitrary family, a nonzero scale and arbitrary non-Hermitian input. -/
example {d L : ℕ} (hL : 3 ≤ L) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (hK : ∀ a, IsGKLS (K a)) (s : Finset A)
    (hload : WeightBound P (perturbWeight P K) 1) (O : Block (Spin (TorusSite d L))) :
    totalQ (EntryFlow.flow (observableDual (familyGen 1 0 1 7 1 P K s)) 1 O) ≤
    Real.exp (reducedRate d 1 * 1) * totalQ O :=
  (reduced_propagation_bound 1 0 1 7 1 P K (by norm_num) zero_le_one le_rfl hK
    hL 1 zero_le_one hload s).total 1 zero_le_one O

example {V : Type} [Fintype V] [DecidableEq V] (O : Block (Spin V)) :
    pauliAverage (fun _ => False) O = O :=
  spinAd_fixed_average (fun _ => False) O fun _ h => h.elim

example (O : Block (Spin Empty)) : O = normalizedSpinTrace O • (1 : Block (Spin Empty)) := by
  rw [← pauliAverage_all]
  exact (spinAd_fixed_average _ _ fun i => i.elim).symm

example (O : Block (Spin (Fin 2))) :
    ‖O - ((4:ℂ)⁻¹ * matrixTrace _ O) • (1 : Block (Spin (Fin 2)))‖ ≤
      (1/2:ℝ) * (fullQ 0 O + fullQ 1 O) := by
  have h := pauli_global_bound O
  norm_num [normalizedSpinTrace, Fin.sum_univ_two] at h ⊢
  exact h

example (O : Block (Spin (Fin 2))) :
    ‖O - pauliAverage (fun i => i = 0) O‖ ≤ (1/2:ℝ) * fullQ 0 O := by
  simpa [Finset.sum_filter] using pauli_average_bound (fun i => i = 0) O

example (O : Block (Spin (Fin 3))) : (∑ k, fullQ k O) ≤ 12 * ‖O‖ := by
  have h := fullQ_sum_upper O
  norm_num at h
  exact h


example (c : ℝ) (h : c < 1/2) :
    ¬ (∀ O : Block (Spin (Fin 2)), O.IsHermitian →
      ‖O - pauliAverage (fun i => i = 0) O‖ ≤
        c * ∑ k ∈ Finset.univ.filter (fun i => i = 0), fullQ k O) := by
  rw [pauli_average_sharp_hermitian (0 : Fin 2) (fun i => i = 0) rfl c]
  exact not_le.mpr h

example (i : Fin 3) :
    ‖spinZ i - pauliAverage (fun _ => True) (spinZ i)‖ = 1 ∧
      (∑ k, fullQ k (spinZ i)) = 2 := by
  simpa only [Finset.filter_true] using spinZ_extremizer i (fun _ => True) trivial

example :
    inducedNorm (onSupport (fun j : Fin 5 => j ≠ 3)
      ((xDifference (⟨2,by decide⟩ : {j : Fin 5 // j ≠ 3})).restrictScalars ℝ)) = 2 := by
  rw [onSupport_xDifference, xDifference_norm]

example {V : Type} [Fintype V] [DecidableEq V] (i : V)
    (P : V → Prop) [DecidablePred P] (hi : P i) :
    ‖onSupport P ((xDifference (⟨i,hi⟩ : {j // P j})).restrictScalars ℝ)
      (spinZ i)‖ = 2 := by
  rw [onSupport_xDifference i P hi, LinearMap.restrictScalars_apply, xDifference_attains]

example (D : EndBlock (Fin 2)) (hD : IsGKLS D) (t : ℝ) (ht : 0 ≤ t) :
    ‖flowDual D t nilShift‖ ≤ 1 := by
  rw [flowDual_eq_exp D hD, ← nilShift_norm]
  exact flow_contraction D hD t ht _

example {V : Type} [Fintype V] [DecidableEq V]
    (D : EndBlock V) (hD : IsGKLS D) (s t : ℝ) (hst : s ≤ t) (O : Block V) :
    ‖flowDual D t O‖ ≤ ‖flowDual D s O‖ := by
  conv_lhs => rw [← sub_add_cancel t s, flowDual_add D hD, flowDual_eq_exp D hD]
  exact flow_contraction D hD _ (sub_nonneg.mpr hst) _

example {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    (D : EndBlock V) (hD : IsGKLS D) (t : ℝ) (ht : 0 ≤ t) (O : Block (A × V)) :
    ‖amp A (flowDual D t) O‖ ≤ ‖O‖ := by
  rw [← flowDual_amp A D hD, flowDual_eq_exp _ (hD.ampGen A)]
  exact flow_contraction _ (hD.ampGen A) _ ht _


example {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]
    (K : EndBlock (Spin {e // P e})) (hK : IsGKLS K)
    (t : ℝ) (ht : 0 ≤ t) (O : Block (Spin V)) :
    ‖EntryFlow.flow (onSupport P (observableDual K)) t O‖ ≤ ‖O‖ := by
  rw [← observableDual_onSupport P K hK]
  exact flow_contraction _ (onSupport_gkls P hK) _ ht _

example (T : ℝ) (hT : 0 ≤ T) (c : ℝ) :
    -max T c ≤ -max 0 c := by
  have h := backward_comparison (0 : Matrix Unit Unit ℝ) (fun _ _ => le_rfl)
    T hT (fun t _ => -max t c) (fun _ => (continuous_id'.max continuous_const).neg)
    (by
      intro t _ _ i ε hε
      filter_upwards [eventually_mem_nhdsWithin] with h hh
      have he : 0 < h := hh
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      exact (sub_nonpos.mpr (neg_le_neg (max_le_max (sub_le_self _ he.le) le_rfl))).trans
        (mul_pos he hε).le) ()
  simpa [propExp] using h

example (T c : ℝ) (hT : 0 ≤ T) (hc : 0 ≤ c)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ i j, 0 ≤ M i j) (k : Fin 2) :
    c ≤ ∑ j, propExp M T k j * c := by
  refine backward_comparison M hM T hT (fun _ _ => c) (fun _ => continuous_const) ?_ k
  intro t _ _ i ε hε
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  rw [sub_self]
  exact mul_nonneg (le_of_lt (show 0 < h from hh))
    (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) hc) hε.le)

example {V : Type} [Fintype V] [DecidableEq V] (D : EndBlock (Spin V)) (hD : IsGKLS D)
    (hc : ∀ i z O, spinAd i z (observableDual D O) = observableDual D (spinAd i z O))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin V)) (i : V) :
    fullQ i (EntryFlow.flow (observableDual D) T O) ≤ fullQ i O := by
  have h := flow_propagate D hD (0 : Matrix V V ℝ) (fun _ _ => le_rfl)
    (by intro j Y; simp [hc]) T hT O i
  simpa [propExp, Matrix.one_apply] using h

example {V : Type} [Fintype V] [DecidableEq V] (D : EndBlock (Spin V)) (hD : IsGKLS D)
    (M : Matrix V V ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hc : ∀ i O, ‖spinAd i false (observableDual D O) - observableDual D (spinAd i false O)‖ ≤
      ∑ l, M i l * fullQ l O)
    (hz : ∀ i O, spinAd i true (observableDual D O) = observableDual D (spinAd i true O))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin V)) (i : V) :
    fullQ i (EntryFlow.flow (observableDual D) T O) ≤ ∑ j, propExp M T i j * fullQ j O := by
  apply flow_propagate D hD M hM _ T hT O i
  intro j Y
  rw [hz, sub_self, norm_zero, add_zero]
  exact hc j Y

example {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L) (c : ℂ) :
    observableDual (torusSiteGen J h β κ i) (Matrix.diagonal (fun _ => c)) = 0 := by
  rw [torusSite_diagonal]
  simp

example {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L) (f : Spin (TorusSite d L) → ℂ)
    (σ τ : Spin (TorusSite d L)) (hst : σ ≠ τ) :
    observableDual (torusSiteGen J h β κ i) (Matrix.diagonal f) σ τ = 0 := by
  rw [torusSite_diagonal, Matrix.diagonal_apply_ne _ hst]

example {d L : ℕ} (i : TorusSite d L) (η : Spin {k // k ∈ closedNbr i})
    (ρ : Block (Spin {k // k ∉ closedNbr i})) (a b : Spin {k // k ∉ closedNbr i}) :
    nbrBasis i η ρ ((supportSplit (fun k => k ∈ closedNbr i)).symm (a,η))
      ((supportSplit (fun k => k ∈ closedNbr i)).symm (b,η)) = ρ a b := by
  let e := supportSplit (fun k => k ∈ closedNbr i)
  change (if (e (e.symm (a,η))).2 = η ∧ (e (e.symm (b,η))).2 = η
    then ρ (e (e.symm (a,η))).1 (e (e.symm (b,η))).1 else 0) = ρ a b
  simp

example {d L : ℕ} (J h κ : ℝ) (i : TorusSite d L) (η : Spin {k // k ∈ closedNbr i})
    (ρ : Block (Spin {k // k ∉ closedNbr i})) :
    torusSiteGen J h 0 κ i (nbrBasis i η ρ) =
      (1/2 : ℝ) • (nbrBasis i (fullFlip (nbrCenter i) η) ρ - nbrBasis i η ρ) := by
  rw [torusSite_basis]
  norm_num [isingRate]

example (j : TorusSite 1 11) :
    outsideTerms j 4 (fun (_ : Fin 3) _ => False) = Finset.univ := by
  ext a
  simp [mem_outsideTerms]

example (j : TorusSite 1 11) :
    outsideTerms j 4 (fun (_ : Fin 3) x => x = j) = ∅ := by
  ext a
  simp only [mem_outsideTerms, Finset.notMem_empty, iff_false]
  exact fun h => h j ((mem_geoBall j j 4).mpr (by rw [torusDepth_self]; decide)) rfl

example {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]
    (K : EndBlock (Spin {x // P x})) (i : V) (hi : ¬ P i) (O : Block (Spin V)) :
    onSupport P K (spinAd i true (spinAd i false O)) =
      spinAd i true (spinAd i false (onSupport P K O)) := by
  rw [support_disjoint_comm P K i hi, support_disjoint_comm P K i hi]

example : reducedRate 2 0 = 50 ∧ propRate 2 0 0 = 100 := by
  norm_num [reducedRate, propRate]

example : ⌈2 * (2 : ℝ) * Real.exp 2 + reducedRate 2 0 + 4⌉₊ = 84 := by
  have hl : (29/4 : ℝ) < Real.exp 2 := by
    calc
      _ < ((1/52 : ℝ) + 1) ^ 104 := by norm_num
      _ ≤ Real.exp (1/52) ^ 104 :=
        pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have hu : Real.exp 2 ≤ 15/2 := by
    have hh : Real.exp (1/68) ≤ 68/67 := by
      have h := Real.add_one_le_exp (-(1/68))
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
      norm_num at h
      exact h
    calc
      _ = Real.exp (1/68) ^ 136 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ (68/67 : ℝ) ^ 136 := pow_le_pow_left₀ (Real.exp_pos _).le hh _
      _ ≤ 15/2 := by norm_num
  rw [Nat.ceil_eq_iff (by decide)]
  norm_num [reducedRate]
  constructor <;> linarith

example (j : TorusSite 1 3) :
    ∑ i, reducedMatrix (fun (_ : Fin 2) _ => True) (fun _ => 1) i j = 30 := by
  rw [reducedMatrix_column_eq _ _ (by decide : 3 ≤ 3)]
  norm_num [reducedRate, siteLoad, TorusSite, Fintype.card_fun]

example : speedTheta 1 (halfLayer 63) 1 ≤ Real.exp (-(18+2)*1) := by
  rw [show (18:ℝ) = reducedRate 1 0 by norm_num [reducedRate]]
  exact speedTheta_half_reduced 1 63 0 1
    (by decide) le_rfl le_rfl (by norm_num [reducedRate])

example {d L : ℕ} (J h β κ κ' : ℝ) (i k : TorusSite d L)
    (O : Block (Spin (TorusSite d L))) :
    spinAd k false (observableDual (torusSiteGen J h β κ i) O) -
      observableDual (torusSiteGen J h β κ i) (spinAd k false O) =
    spinAd k false (observableDual (torusSiteGen J h β κ' i) O) -
      observableDual (torusSiteGen J h β κ' i) (spinAd k false O) :=
  (torusSiteGen_defect J h β κ i k false O).trans
    (torusSiteGen_defect J h β κ' i k false O).symm
