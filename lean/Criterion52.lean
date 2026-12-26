import Dephasing51
import Theorem51
import ClassicalMarkov
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Invariance of the classical comparison gap under field reversal

Global spin reversal exchanges the two initial conditions and negates
the measured spin. The two signs cancel in the half-difference.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

def reverseSpin52 {V : Type} (σ : Spin V) : Spin V := fun i => !(σ i)

theorem reverse_sign52 (a : Bool) : spinSign (!a) = -spinSign a := by
  cases a <;> simp [spinSign]

theorem reverse_write52 {V : Type} [DecidableEq V] (σ : Spin V) (i : V) (a : Bool) :
    reverseSpin52 (Function.update σ i a) = Function.update (reverseSpin52 σ) i (!a) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [reverseSpin52]
  · simp [reverseSpin52, hj]

def reverseObs52 (V : Type) [Fintype V] : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) where
  toFun f σ := f (reverseSpin52 σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun σ => continuous_apply (reverseSpin52 σ)

theorem reverse_prob52 {d b : ℕ} (J h β : ℝ) (i : TorusSite d b) (σ : Spin (TorusSite d b)) :
    torusProb J (-h) β i (reverseSpin52 σ) = 1 - torusProb J h β i σ := by
  have hf : graphField torusNbr J (-h) i (reverseSpin52 σ) = -graphField torusNbr J h i σ := by
    simp only [graphField, reverseSpin52, reverse_sign52, Finset.sum_neg_distrib]
    ring
  unfold torusProb isingProb
  rw [hf, mul_neg, isingRate_neg]

theorem reverse_heat52 (d b : ℕ) (J h β : ℝ) :
    SemiconjBy (reverseObs52 (TorusSite d b)) (heatQ (torusProb J (-h) β))
      (heatQ (torusProb J h β)) := by
  apply ContinuousLinearMap.ext
  intro f
  funext σ
  change heatQ (torusProb J (-h) β) f (reverseSpin52 σ) =
    heatQ (torusProb J h β) (fun τ => f (reverseSpin52 τ)) σ
  rw [heatQ_apply, heatQ_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [reverse_prob52]
  simp only [weigh, reverse_write52, Bool.not_true, Bool.not_false, sub_sub_cancel]
  rw [add_comm]

theorem reverse_gap52 {d b : ℕ} (J h β T : ℝ) (x : TorusSite d b) :
    heatGap (torusProb J (-h) β) T x = heatGap (torusProb J h β) T x := by
  let +nondep : NormedAlgebra ℚ ((Spin (TorusSite d b) → ℝ) →L[ℝ] (Spin (TorusSite d b) → ℝ)) :=
    .restrictScalars ℚ ℝ _
  have hc := ((reverse_heat52 d b J h β).smul_right T).exp_right
  have hs : reverseObs52 (TorusSite d b) (spinObs x) = -spinObs x :=
    funext fun σ => reverse_sign52 (σ x)
  have he (a : Bool) :
      evolveAt (heatQ (torusProb J (-h) β)) T (spinObs x) (fun _ => !a) =
        -evolveAt (heatQ (torusProb J h β)) T (spinObs x) (fun _ => a) := by
    have hh : evolveAt (heatQ (torusProb J (-h) β)) T (spinObs x) (fun _ => !a) =
        evolveAt (heatQ (torusProb J h β)) T
          (reverseObs52 (TorusSite d b) (spinObs x)) (fun _ => a) :=
      congrArg (fun A : (Spin (TorusSite d b) → ℝ) →L[ℝ] (Spin (TorusSite d b) → ℝ) =>
        A (spinObs x) (fun _ => a)) hc
    rw [hh, hs, evolveAt, map_neg]
    rfl
  unfold heatGap
  have hp := he false
  have hm := he true
  simp only [Bool.not_true, Bool.not_false] at hp hm
  rw [hp, hm]
  ring

theorem uTorus_abs52 (d b : ℕ) (hb : 3 ≤ b) (J h β T : ℝ) :
    uTorus d b hb J |h| β T = uTorus d b hb J h β T := by
  rcases le_total 0 h with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs]
    exact reverse_gap52 J h β T _

end
end IsingStability.Stopped.Family48

/-!
# A fixed finite-size test shared by the passing models

Both appearances of the damping rate come from the same family bound.
We retain the original propagation budget and perturbation threshold.
The large-volume conclusion is uniform over the models passing this test.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open scoped Matrix.Norms.L2Operator
noncomputable section

/-- The physical comparison torus uses the original signed field. -/
def comparisonTest52 (d R b : ℕ) (hb : 3 ≤ b) (κ M T : ℝ) (m : Model) : ℝ :=
  boxVol d R * (uTorus d b hb m.J m.h m.β T + 6 * Real.exp (-T) +
    2 * Real.exp (-commonRate κ M * T))

/-- The comparison side in the family test is exactly the cut diameter plus three. -/
def familyTest52 (d R : ℕ) (κ M T : ℝ) (m : Model) : ℝ :=
  comparisonTest52 d R (2*R+3) (by omega) κ M T m

variable {d L b : ℕ} {κ M : ℝ} {F : Set Model} {m : Model}
    (u : UniformDephasing d κ F M) (hm : m ∈ F) (hk : 0 ≤ κ)

section Cut
variable (hL : 3 ≤ L) (R : ℕ) (ε : ℝ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (G : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (he : 0 ≤ ε) (hG : ∀ a, IsGKLS (G a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

include u hm hk he hG hT

theorem common_cut_z (j i : TorusSite d L) (hi : i ∈ geoBall j R) :
    fullZ i (torusCutFlow hL R m.J m.h m.β κ ε P G j T O) ≤
      Real.exp (-commonRate κ M * T) * fullZ i O := by
  rw [torus_cut_evolution hL R m.J m.h m.β κ ε P G hk he hG]
  exact (u.site m hm hL ε he P G hG _ i
    (fun a ha => (mem_outsideTerms j R P a).mp ha i hi) T hT O).2

/-- Lemma 3.6 at the common rate, with the commutation identity. -/
theorem common_discard_ball (j : TorusSite d L) :
    torusCutFlow hL R m.J m.h m.β κ ε P G j T (torusPinch j R O) =
      torusPinch j R (torusCutFlow hL R m.J m.h m.β κ ε P G j T O) ∧
    fullX j (torusCutFlow hL R m.J m.h m.β κ ε P G j T O) ≤
      fullX j (torusCutFlow hL R m.J m.h m.β κ ε P G j T (torusPinch j R O)) +
      Real.exp (-commonRate κ M * T) * ∑ i ∈ geoBall j R, fullZ i O := by
  have hc := torusPinch_comm j R hL m.J m.h m.β κ ε P G hk he hG T O
  refine ⟨hc, ?_⟩
  rw [hc, torusPinch_eq_spinPinch, Finset.mul_sum]
  exact (spinPinch_X _ _ _).trans (add_le_add le_rfl (Finset.sum_le_sum
    (common_cut_z u hm hk hL R ε P G he hG T hT O j)))

theorem common_discard_sum :
    (∑ j, fullX j (torusCutFlow hL R m.J m.h m.β κ ε P G j T O)) ≤
      stoppedSum (torusCutFlow hL R m.J m.h m.β κ ε P G) R T O +
      boxVol d R * Real.exp (-commonRate κ M * T) * totalZ O := by
  let o : TorusSite d L := fun _ => ⟨0, by omega⟩
  refine (Finset.sum_le_sum fun j _ =>
    (common_discard_ball u hm hk hL R ε P G he hG T hT O j).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, geoBall_sum_card o, mul_left_comm, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (geoBall_le_box o R) (Real.exp_pos _).le) (totalZ_nonneg O))

include hL in
theorem common_z_budget (he1 : ε ≤ 1) (B : ℝ) (hB : 0 ≤ B)
    (hload : WeightBound P (perturbWeight P G) B) :
    totalZ (EntryFlow.flow (observableDual (familyGen m.J m.h m.β κ ε P G Finset.univ)) T O) ≤
      Real.exp (-commonRate κ M * T) * totalZ O +
      ε * B * expBudget (propRate d κ B) T * totalQ O := by
  have hx := u.total m hm hL ε he P G hG B hB hload Finset.univ T hT O
  have hp := common_propagation_bound m.J m.h m.β κ ε P G hk he he1 hG hL B hB hload Finset.univ
  have hi := expBudget_integral (propRate d κ B) T (propRate_pos d κ B hk hB) hT (totalQ O)
  rw [mul_assoc (ε * B)]
  exact hx.original.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx.integral.mono_real hi hT (fun t ht => hp.total t ht.1 O)) (mul_nonneg he hB)))

end Cut

section Step
variable (hd : 0 < d) (R : ℕ) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (G : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (he : 0 ≤ ε) (hG : ∀ a, IsGKLS (G a)) (T : ℝ) (hT : 1 ≤ T)
    (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
    (B : ℝ) (hB : 0 < B) (hload : WeightBound P (perturbWeight P G) B)
    (hr : (R : ℝ) = originalSlope d κ B * T)

include u hm hk hd hl hb he hG hT hO hB hload hr

/- The archived stopped bound charges at most V_R exp(-T). The extra slack
in the printed test can be discarded without changing the threshold. -/
theorem common_step_bound (he1 : ε ≤ 1) :
    totalQ (EntryFlow.flow (observableDual (familyGen m.J m.h m.β κ ε P G Finset.univ)) T O) ≤
      (comparisonTest52 d R b (by omega) κ M T m +
        ε * B * (boxVol d R + 1) * expBudget (propRate d κ B) T) * totalQ O := by
  have hL : 3 ≤ L := by omega
  have ht := zero_le_one.trans hT
  obtain ⟨h4,hs⟩ := original_radius d R κ B T hd hk hB.le hT hr
  have hx := switch_off_near_site hL R m.J m.h m.β κ ε P G hk he he1 hG T ht O B hB.le hload
  have hc := common_discard_sum u hm hk hL R ε P G he hG T ht O
  have hp := stopped_short_radius hd R h4 hl hb m.J m.h m.β κ ε P G m.hJ.le m.hb
    hk he he1 hG T O hO B hB.le hload hT hs
  have hz := common_z_budget u hm hk hL ε P G he hG T ht O he1 B hB.le hload
  have hq : totalZ O ≤ totalQ O := by rw [totalQ_eq]; exact le_add_of_nonneg_left (totalX_nonneg O)
  have hco := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ (boxVol d R + 1) * Real.exp (-commonRate κ M * T) by
      have := boxVol_pos d R
      positivity)
  have hv := mul_le_mul_of_nonneg_right (boxVol_mono d (Nat.sub_le R 2))
    (uTorus_mem d b (by omega) m.J m.h m.β T m.hJ.le m.hb ht).1
  have hw := mul_le_mul_of_nonneg_right (boxVol_one_le d R) (Real.exp_pos (-commonRate κ M*T)).le
  have heT := mul_nonneg (boxVol_pos d R).le (Real.exp_pos (-T)).le
  rw [totalQ_eq (EntryFlow.flow _ _ _), comparisonTest52]
  linarith only [hx, hc, hp, hz, hco, mul_le_mul_of_nonneg_right hv (totalQ_nonneg O),
    mul_le_mul_of_nonneg_right hw (totalQ_nonneg O), mul_nonneg heT (totalQ_nonneg O)]

theorem common_test_half
    (htest : comparisonTest52 d R b (by omega) κ M T m ≤ 1/4)
    (hε : ε ≤ originalThreshold d R κ B T) :
    totalQ (EntryFlow.flow (observableDual (familyGen m.J m.h m.β κ ε P G Finset.univ)) T O) ≤
      (1/2) * totalQ O := by
  obtain ⟨he1,het⟩ := le_min_iff.mp hε
  have hv := boxVol_pos d R
  have hp := propRate_pos d κ B hk hB.le
  have hE : 0 < expBudget (propRate d κ B) T :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hp (zero_lt_one.trans_le hT)))) hp
  have hq := (le_div_iff₀ (by positivity : 0 < 4 * B * (boxVol d R + 1) *
    expBudget (propRate d κ B) T)).mp het
  refine (common_step_bound u hm hk hd R hl hb ε P G he hG T hT O hO B hB hload hr he1).trans
    (mul_le_mul_of_nonneg_right ?_ (totalQ_nonneg O))
  linarith only [htest, hq]

end Step

/-- The large-size implication of Theorem 5.1 permits equality at one quarter. -/
theorem common_criterion52 (u : UniformDephasing d κ F M) (hm : m ∈ F)
    (hk : 0 ≤ κ) (hd : 0 < d) (R : ℕ) (hb : 2*R+3 ≤ b)
    (B : ℝ) (hB : 0 < B) (T : ℝ) (hT : 1 ≤ T)
    (hr : (R : ℝ) = originalSlope d κ B * T)
    (htest : comparisonTest52 d R b (by omega) κ M T m ≤ 1/4) :
    ∀ L : ℕ, 2*R+3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ originalThreshold d R κ B T →
      SizeEstimate d L m.J m.h m.β κ B ε (Real.log 2 / T) := by
  intro L hl ε he hε A inst P G dec hG hload
  exact mixing_from_Q_half _ (familyGen_gkls m.J m.h m.β κ ε P G _ hk he hG)
    T (zero_lt_one.trans_le hT) fun O hO =>
    common_test_half u hm hk hd R hl hb ε P G he hG T hT O hO B hB hload hr htest hε

/-- One fixed test, one threshold and one rate, for all the models passing it. -/
theorem large_family52 (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (B : ℝ) (hB : 0 < B) (T : ℕ) (hT : 1 ≤ T)
    (R : ℕ) (hr : R = originalSlope d κ B * T) :
    0 < originalThreshold d R κ B T ∧ 0 < Real.log 2 / (T:ℝ) ∧
    ∀ m ∈ F, familyTest52 d R κ M T m < 1/4 →
      ∀ L : ℕ, 2*R+3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ originalThreshold d R κ B T →
        SizeEstimate d L m.J m.h m.β κ B ε (Real.log 2 / (T:ℝ)) := by
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have ht0 := zero_lt_one.trans_le ht
  exact ⟨original_threshold_pos d R κ B T hk hB ht0,
    div_pos (Real.log_pos (by norm_num)) ht0, fun n hn hpass =>
      common_criterion52 u hn hk hd R (b := 2*R+3) le_rfl B hB T ht
        (by exact_mod_cast hr) hpass.le⟩

/-- The prefactor as printed in (5.3) is also admissible. -/
theorem large_printed52 (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (B : ℝ) (hB : 0 < B) (T : ℕ) (hT : 1 ≤ T)
    (R : ℕ) (hr : R = originalSlope d κ B * T)
    (hm : m ∈ F) (hpass : familyTest52 d R κ M T m < 1/4)
    (hl : 2*R+3 ≤ L) (ε : ℝ) (he : 0 ≤ ε) (hε : ε ≤ originalThreshold d R κ B T) :
    AllPerturbations d L m.J m.h m.β κ ε B
      (8 * Real.exp (propRate d κ B * T) * ((L^d : ℕ) : ℝ)) (Real.log 2 / (T:ℝ)) := by
  have ht : 0 ≤ (T : ℝ) := by positivity
  have h8 : (8:ℝ) ≤ 8 * Real.exp (propRate d κ B * T) :=
    le_mul_of_one_le_right (by norm_num)
      (Real.one_le_exp_iff.mpr (mul_nonneg (propRate_pos d κ B hk hB.le).le ht))
  exact allPerturbations_mono d L m.J m.h m.β κ ε B (by positivity : 0 ≤ 8 * ((L^d : ℕ) : ℝ))
    (mul_le_mul_of_nonneg_right h8 (by positivity)) le_rfl
    ((large_family52 hd hk u B hB T hT R hr).2.2 m hm hpass L hl ε he hε)

end
end IsingStability.Stopped.Family48

/-! Relation to the comparison torus after normalizing the field. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

theorem familyTest52_abs (d R : ℕ) (κ M T : ℝ) (m : Model) :
    familyTest52 d R κ M T m =
      boxVol d R * (uTorus d (2*R+3) (by omega) m.J |m.h| m.β T +
        6 * Real.exp (-T) + 2 * Real.exp (-commonRate κ M * T)) := by
  rw [uTorus_abs52]
  rfl

end
end IsingStability.Stopped.Family48

/-!
# A common classical atom for the small tori

A favourable reset has probability at least δ at every site, including
when the field is negative. For a set S of sites let q_S(t) denote the
chance they all carry the favourable spin. The generator gives
q'_S + N q_S ≥ δ ∑ i ∈ S, q_{S \\ {i}}. Induction recovers precisely
the lower bound needed at unit time, with no factorial loss.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

variable {d L L₀ : ℕ} {M : ℝ} {m : Model}

/-- The choice of spin is allowed to depend on the field. -/
theorem favourable_reset (hL : 3 ≤ L) (hm : deficit d m ≤ M) :
    ∃ b : Bool, ∀ (i : TorusSite d L) (x : Spin (TorusSite d L)),
      resetFloor M ≤ if b then torusProb m.J m.h m.β i x
        else 1 - torusProb m.J m.h m.β i x := by
  rcases le_total 0 m.h with hh|hh
  · refine ⟨true, fun i x => ?_⟩
    have he : resetFloor (deficit d m) = sectorRate d m false := by
      simp [sectorRate, deficit, H, abs_of_nonneg hh, spinSign, sub_eq_add_neg]
    apply (resetFloor_anti hm).trans
    rw [he, sector_polar hL m i, torusLoss, isingRate_loss]
    exact torusProb_mono m.J m.h m.β m.hJ.le m.hb i
      (show (fun _ => false) ≤ x from fun _ => Bool.false_le _)
  · refine ⟨false, fun i x => ?_⟩
    have he : resetFloor (deficit d m) = sectorRate d m true := by
      simp [sectorRate, deficit, H, abs_of_nonpos hh, spinSign, sub_eq_add_neg]
    apply (resetFloor_anti hm).trans
    rw [he, sector_polar hL m i, torusLoss, isingRate_loss]
    exact sub_le_sub_left (torusProb_mono m.J m.h m.β m.hJ.le m.hb i
      (show x ≤ (fun _ => true) from fun _ => Bool.le_true _)) 1

def onSet52 (b : Bool) (S : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) : ℝ :=
  if ∀ i ∈ S, x i = b then 1 else 0

theorem onSet52_nonneg (b : Bool) (S : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) :
    0 ≤ onSet52 b S x := by
  unfold onSet52
  split <;> norm_num

theorem onSet52_update (b : Bool) (S : Finset (TorusSite d L))
    (x : Spin (TorusSite d L)) (i : TorusSite d L) :
    onSet52 b S (Function.update x i b) = onSet52 b (S.erase i) x := by
  have he : (∀ j ∈ S, Function.update x i b j = b) ↔ (∀ j ∈ S.erase i, x j = b) := by
    constructor
    · intro h j hj
      rw [Finset.mem_erase] at hj
      simpa only [Function.update_of_ne hj.1] using h j hj.2
    · intro h j hj
      by_cases he : j = i
      · rw [he, Function.update_self]
      rw [Function.update_of_ne he]
      exact h j (Finset.mem_erase.mpr ⟨he,hj⟩)
  simp only [onSet52, he]

theorem reset_drift (m : Model) (δ : ℝ) (b : Bool)
    (hb : ∀ (i : TorusSite d L) (x : Spin (TorusSite d L)),
      δ ≤ if b then torusProb m.J m.h m.β i x else 1 - torusProb m.J m.h m.β i x)
    (S : Finset (TorusSite d L)) (x : Spin (TorusSite d L)) :
    ∑ i ∈ S, δ * onSet52 b (S.erase i) x ≤
      ((L^d : ℕ) : ℝ) * onSet52 b S x +
        heatQ (torusProb m.J m.h m.β) (onSet52 b S) x := by
  let g (i : TorusSite d L) := weigh (torusProb m.J m.h m.β i x)
    (fun c => onSet52 b S (Function.update x i c))
  have hpos (i : TorusSite d L) : 0 ≤ g i := by
    have hp := torusProb_mem m.J m.h m.β i x
    exact add_nonneg (mul_nonneg hp.1 (onSet52_nonneg _ _ _))
      (mul_nonneg (sub_nonneg.mpr hp.2) (onSet52_nonneg _ _ _))
  calc
    _ ≤ ∑ i ∈ S, g i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← onSet52_update]
      have hu := mul_le_mul_of_nonneg_right (hb i x) (onSet52_nonneg b S (Function.update x i b))
      have hp := torusProb_mem m.J m.h m.β i x
      apply hu.trans
      cases b
      · exact le_add_of_nonneg_left (mul_nonneg hp.1 (onSet52_nonneg _ _ _))
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp.2) (onSet52_nonneg _ _ _))
    _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (fun i _ _ => hpos i)
    _ = _ := by
      rw [heatQ_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        torusSite_card, nsmul_eq_mul, add_sub_cancel]

/-- Integrating factor for a lower bound by a monomial. -/
theorem reset_integrate {f g : ℝ → ℝ} (k : ℕ) (a δ : ℝ)
    (hzero : 0 ≤ f 0) (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t, 0 ≤ t → ((k+1:ℕ):ℝ) * (δ*t)^k * δ ≤
      Real.exp (a*t) * (a*f t + g t))
    (t : ℝ) (ht : 0 ≤ t) :
    (δ*t)^(k+1) ≤ Real.exp (a*t) * f t := by
  let F := fun s => Real.exp (a*s) * f s - (δ*s)^(k+1)
  have hF (s : ℝ) : HasDerivAt F (Real.exp (a*s) * (a*f s + g s) -
      ((k+1:ℕ):ℝ) * (δ*s)^k * δ) s := by
    apply (((((hasDerivAt_id' s).const_mul a).exp).mul (hd s)).sub
      (((hasDerivAt_id' s).const_mul δ).fun_pow (k+1))).congr_deriv
    simp only [Nat.add_sub_cancel, mul_one]
    ring
  have hm : MonotoneOn F (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).hasDerivWithinAt)
    intro s hs
    exact sub_nonneg.mpr (hb s (interior_subset hs))
  have hi : 0 ≤ F 0 := by simpa [F] using hzero
  exact sub_nonneg.mp (hi.trans (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht))

theorem reset_subset (m : Model) (δ : ℝ) (hδ : 0 ≤ δ) (b : Bool)
    (hb : ∀ (i : TorusSite d L) (x : Spin (TorusSite d L)),
      δ ≤ if b then torusProb m.J m.h m.β i x else 1 - torusProb m.J m.h m.β i x)
    (x : Spin (TorusSite d L)) (k : ℕ) (S : Finset (TorusSite d L)) (hk : S.card = k)
    (t : ℝ) (ht : 0 ≤ t) :
    (δ*t)^k ≤ Real.exp (((L^d:ℕ):ℝ)*t) *
      evolveAt (heatQ (torusProb m.J m.h m.β)) t (onSet52 b S) x := by
  induction k generalizing S t with
  | zero =>
    rw [Finset.card_eq_zero.mp hk, classical_kernel_test]
    simp only [onSet52, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ite_true,
      mul_one, classical_kernel_sum, pow_zero]
    exact Real.one_le_exp (by positivity)
  | succ k ih =>
    let Q := heatQ (torusProb (d := d) (b := L) m.J m.h m.β)
    let N : ℝ := ((L^d : ℕ) : ℝ)
    let f := onSet52 b S
    refine reset_integrate (f := fun s => evolveAt Q s f x)
      (g := fun s => evolveAt Q s (Q f) x) k N δ ?_ ?_ ?_ t ht
    · rw [evolveAt_zero]
      exact onSet52_nonneg b S x
    · intro s
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Spin (TorusSite d L) => ℝ)
        x).hasFDerivAt.comp_hasDerivAt s (evolveAt_deriv_right Q s f)
    intro s hs
    calc
      _ = ∑ _i ∈ S, (δ*s)^k * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, hk, mul_assoc]
      _ ≤ ∑ i ∈ S, Real.exp (N*s) *
          evolveAt Q s (onSet52 b (S.erase i)) x * δ := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (ih (S.erase i) (by rw [Finset.card_erase_of_mem hi,hk,Nat.add_sub_cancel]) s hs) hδ
      _ = Real.exp (N*s) * ∑ y, classicalKernel m.J m.h m.β s x y *
            (∑ i ∈ S, δ * onSet52 b (S.erase i) y) := by
        unfold Q
        simp only [classical_kernel_test, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      _ ≤ Real.exp (N*s) * ∑ y, classicalKernel m.J m.h m.β s x y *
            (N * f y + Q f y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (reset_drift m δ b hb S y)
            (classical_kernel_nonneg _ _ _ s hs x y)) (Real.exp_pos _).le
      _ = _ := by
        unfold Q
        rw [classical_kernel_test, classical_kernel_test]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        simp only [mul_left_comm (classicalKernel m.J m.h m.β s x _) N]


theorem small_atom (hL : 3 ≤ L) (hs : L ≤ L₀) (hm : deficit d m ≤ M) :
    ∃ z : Spin (TorusSite d L), ∀ x,
      (resetFloor M / Real.exp 1)^(L₀^d) ≤ classicalKernel m.J m.h m.β 1 x z := by
  obtain ⟨b,hb⟩ := favourable_reset hL hm
  have hd := resetFloor_pos M
  have hu : resetFloor M / Real.exp 1 ≤ 1 := by
    apply (div_le_one (Real.exp_pos 1)).mpr
    apply le_trans _ (Real.one_le_exp zero_le_one)
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)
  refine ⟨fun _ => b, fun x => ?_⟩
  have hcard : (Finset.univ : Finset (TorusSite d L)).card = L^d :=
    (Finset.card_univ.trans (torusSite_card d L))
  have hsing : onSet52 (d := d) (L := L) b Finset.univ = Pi.single (fun _ => b) 1 := by
    funext y
    simp only [Pi.single_apply, onSet52, Finset.mem_univ, forall_const]
    simp only [show (∀ i, y i = b) ↔ y = (fun _ => b) from funext_iff.symm]
  have hh := reset_subset m _ hd.le b hb x _ _ hcard 1 zero_le_one
  rw [mul_one, Real.exp_natCast_mul, hsing, mul_comm (Real.exp 1 ^ (L^d))] at hh
  apply le_trans (pow_le_pow_of_le_one (by positivity) hu (Nat.pow_le_pow_left hs d))
  rw [div_pow]
  exact (div_le_iff₀ (by positivity : 0 < Real.exp 1 ^ (L^d))).mpr hh

/-- Subtract the common atom from every row of the last unit step.
The remaining nonnegative kernel has row mass 1-c. -/
theorem tv_of_atom (hL : 3 ≤ L) (m : Model) (c : ℝ)
    (z : Spin (TorusSite d L)) (hz : ∀ x, c ≤ classicalKernel m.J m.h m.β 1 x z)
    (n : ℕ) (t : ℝ) (ht : (n:ℝ) ≤ t) (x : Spin (TorusSite d L)) :
    classicalTV m.J m.h m.β t x ≤ (1-c)^n := by
  let P : ℝ → Spin (TorusSite d L) → Spin (TorusSite d L) → ℝ :=
    classicalKernel m.J m.h m.β
  let g : Spin (TorusSite d L) → ℝ := gibbsProb m.J m.h m.β
  let a : Spin (TorusSite d L) → ℝ := Pi.single z c
  have ha (u y) : 0 ≤ P 1 u y - a y := by
    rw [show a y = if y = z then c else 0 by simp [a, Pi.single_apply]]
    apply sub_nonneg.mpr
    split
    · next h => rw [h]; exact hz u
    · exact classical_kernel_nonneg _ _ _ _ zero_le_one _ _
  have hsum (u) : ∑ y, (P 1 u y - a y) = 1-c := by
    simp [P,a, Finset.sum_sub_distrib, classical_kernel_sum, Pi.single_apply]
  have hn : 0 ≤ 1-c := by
    rw [← hsum x]
    exact Finset.sum_nonneg fun y _ => ha x y
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero] at ht
    rw [classicalTV, pow_zero, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ y, (P t x y + g y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h₁ : 0 ≤ P t x y := classical_kernel_nonneg _ _ _ _ ht _ _
        have h₂ : 0 ≤ g y := (gibbsProb_pos _ _ _ _).le
        change |P t x y - g y| ≤ _
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg h₁, abs_of_nonneg h₂])
      _ = _ := by
        rw [Finset.sum_add_distrib]
        unfold P g
        rw [classical_kernel_sum, gibbsProb_sum]
        norm_num
  | succ n ih =>
    have hs : (n:ℝ) ≤ t-1 := by push_cast at ht; linarith only [ht]
    let w := fun u => P (t-1) x u - g u
    have he (y) : P t x y - g y = ∑ u, w u * (P 1 u y - a y) := by
      simp only [w,P,g,sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
        ← classical_kernel_add,sub_add_cancel, classical_kernel_sum, gibbsProb_sum,
        classical_gibbs_at m.J m.h m.β hL 1 zero_le_one]
      ring
    have hprev : ∑ u, |w u| ≤ (1-c)^n * 2 :=
      (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (ih (t-1) hs)
    rw [classicalTV, div_le_iff₀ (by norm_num : (0:ℝ) < 2), pow_succ]
    change (∑ y, |P t x y - g y|) ≤ _
    simp only [he]
    calc
      _ ≤ ∑ y, ∑ u, |w u| * (P 1 u y - a y) := by
        refine Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun u _ => by rw [abs_mul,abs_of_nonneg (ha u y)]
      _ = (∑ u, |w u|) * (1-c) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hsum, Finset.sum_mul]
      _ ≤ (1-c)^n * 2 * (1-c) := mul_le_mul_of_nonneg_right hprev hn
      _ = _ := by ring

theorem small_classical (hL : 3 ≤ L) (hs : L ≤ L₀) (hm : deficit d m ≤ M)
    (t : ℝ) (ht : 0 ≤ t) (x : Spin (TorusSite d L)) :
    classicalTV m.J m.h m.β t x ≤ (1 - (resetFloor M / Real.exp 1)^(L₀^d))^⌊t⌋₊ := by
  obtain ⟨z,hz⟩ := small_atom hL hs hm
  exact tv_of_atom hL m _ z hz _ t (Nat.floor_le ht) x

end
end IsingStability.Stopped.Family48

/-! Small tori. Pass from classical total variation to the full quantum
trace norm by subtracting the Gibbs mean of each Hermitian test. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L L₀ : ℕ} {κ M : ℝ} {F : Set Model} {m : Model}

/-- The unperturbed observable flow preserves the full diagonal projection. -/
theorem pinch_flow52 (m : Model) (κ t : ℝ) (A : Block (Spin (TorusSite d L))) :
    let D := observableDual (referenceGen d L m.J m.h m.β κ)
    spinPinch Finset.univ (EntryFlow.flow D t A) =
      EntryFlow.flow D t (spinPinch Finset.univ A) := by
  intro D
  have hc (i : TorusSite d L) (O) : D (spinAd i true O) = spinAd i true (D O) := by
    simp only [D, dual_sum, sum_at, map_sum, torusSite_Z_comm]
  exact (spinPinch_comm Finset.univ (flowLinear D t)
    (fun i _ => flow_Z_comm D i (hc i) t) A).symm

/-- Use the same rate for every model, including at zero dephasing noise. -/
theorem small_pinch52 (u : UniformDephasing d κ F M) (hm : m ∈ F)
    (hL : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t)
    (A : Block (Spin (TorusSite d L))) (ha : ‖A‖ ≤ 1) :
    let X := EntryFlow.flow (observableDual (referenceGen d L m.J m.h m.β κ)) t A
    ‖X - spinPinch Finset.univ X‖ ≤
      ((L^d : ℕ) : ℝ) * Real.exp (-commonRate κ M * t) := by
  intro X
  have hz (i : TorusSite d L) :
      fullZ i X ≤ Real.exp (-commonRate κ M * t) * fullZ i A := by
    simpa only [familyGen, zero_smul, add_zero, X, referenceGen] using
      (u.site m hm hL 0 le_rfl (fun (_ : Empty) (_ : TorusSite d L) => False)
        (fun a => nomatch a) (fun a => nomatch a) ∅ i (fun a => nomatch a) t ht A).2
  refine (spinPinch_error Finset.univ X).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : TorusSite d L, Real.exp (-commonRate κ M * t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_sub_le (spinAd i true A) A
      rw [spinAd_norm] at h
      have hb : fullZ i A ≤ 2 := h.trans (by linarith only [ha])
      have hu := (hz i).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
      linarith only [hu]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, torusSite_card, nsmul_eq_mul]

/-- Center the classical part at the actual Gibbs mean, paying exactly twice TV. -/
theorem small_center52 (m : Model) (κ t r : ℝ)
    (htv : ∀ x : Spin (TorusSite d L), classicalTV m.J m.h m.β t x ≤ r)
    (A : Block (Spin (TorusSite d L))) (hA : A.IsHermitian) (ha : ‖A‖ ≤ 1) :
    let X := EntryFlow.flow (observableDual (referenceGen d L m.J m.h m.β κ)) t A
    ∃ c : ℝ, matrixTrace _ (torusGibbs d L m.J m.h m.β * A) = (c : ℂ) ∧
      ‖spinPinch Finset.univ X - c • (1 : Block (Spin (TorusSite d L)))‖ ≤ 2*r := by
  intro X
  let f := fun x => (A x x).re
  have hdiag (x) : A x x = (f x : ℂ) :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (hA.apply x x))
  have hpin : spinPinch Finset.univ A = heatDiag f := by
    rw [fullPinch_eq_diag, heatDiag]
    exact congrArg Matrix.diagonal (funext hdiag)
  have hf (x) : |f x| ≤ 1 := by
    have hh := (Matrix.norm_apply_le_l2_opNorm A x x).trans ha
    rwa [hdiag, Complex.norm_real, Real.norm_eq_abs] at hh
  let c := ∑ x, gibbsProb m.J m.h m.β x * f x
  refine ⟨c, ?_, ?_⟩
  · simp only [c, torusGibbs, matrixTrace_apply, Matrix.diagonal_mul,
      hdiag, Complex.ofReal_sum, Complex.ofReal_mul]
  · have hh (x : Spin (TorusSite d L)) :
        |evolveAt (heatQ (torusProb m.J m.h m.β)) t f x - c| ≤ 2*r := by
      have he := classical_tv_test m.J m.h m.β t f 1 hf x
      rw [mul_one] at he
      exact he.trans (mul_le_mul_of_nonneg_left (htv x) (by norm_num))
    have hr : 0 ≤ 2*r := (abs_nonneg _).trans (hh (fun _ => false))
    dsimp only [X]
    rw [pinch_flow52, hpin, reference_diagonal_flow, heatDiag, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun x => ?_
    rw [Pi.smul_apply, Complex.real_smul, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hh x

theorem quantum_from_tv52 (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (hm : m ∈ F) (hL : 3 ≤ L) (t : ℝ) (ht : 0 ≤ t) (r : ℝ)
    (htv : ∀ x : Spin (TorusSite d L), classicalTV m.J m.h m.β t x ≤ r) :
    gibbsDistance d L m.J m.h m.β κ t ≤
      ((L^d : ℕ) : ℝ) * Real.exp (-commonRate κ M * t) + 2*r := by
  let D := referenceGen d L m.J m.h m.β κ
  let σ := torusGibbs d L m.J m.h m.β
  have hD : IsGKLS D := zero_gen_gkls m.J m.h m.β κ hk
  have hσ : StationaryState D σ := gibbs_stationary hL m.J m.h m.β κ hk
  apply (mixingDistance_le_iff D hD σ hσ _ t ht).mpr
  intro ρ hρ
  refine traceNorm_le_hermitian _ ((state_hermitian (state_flow D hD t ht ρ hρ)).sub
    (state_hermitian (gibbs_state d L m.J m.h m.β))) _ fun A hA ha => ?_
  let X := EntryFlow.flow (observableDual D) t A
  obtain ⟨c,hc,hdiag⟩ := small_center52 m κ t r htv A hA ha
  have he : ‖X - c • (1 : Block (Spin (TorusSite d L)))‖ ≤
      ((L^d : ℕ) : ℝ) * Real.exp (-commonRate κ M * t) + 2*r :=
    (norm_sub_le_norm_sub_add_norm_sub X (spinPinch Finset.univ X) _).trans
      (add_le_add (small_pinch52 u hm hL t ht A ha) hdiag)
  have htr := psd_trace_mul_bound ρ (X - c • (1 : Block (Spin (TorusSite d L)))) hρ.1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, map_sub, map_smul, hρ.2,
    Complex.one_re, one_mul, Complex.real_smul, mul_one] at htr
  change ‖matrixTrace _ ((EntryFlow.flow D t ρ - torusGibbs d L m.J m.h m.β) * A)‖ ≤ _
  rw [Matrix.sub_mul, map_sub, trace_flow_dual_real D hD, flowDual_eq_exp D hD, hc]
  exact htr.trans he

/-- The right hand side of v4 (6.9), with N₀ = L₀^d. -/
def smallEnvelope52 (d L₀ : ℕ) (κ M t : ℝ) : ℝ :=
  ((L₀^d : ℕ) : ℝ) * Real.exp (-commonRate κ M*t) +
    2 * (1 - (resetFloor M / Real.exp 1) ^ (L₀^d)) ^ ⌊t⌋₊

theorem small_time52 (d L₀ : ℕ) (M : ℝ) (hk : 0 ≤ κ) :
    ∃ T : ℝ, 0 < T ∧ smallEnvelope52 d L₀ κ M T ≤ 1/4 := by
  let a := resetFloor M / Real.exp 1
  have ha : 0 < a := div_pos (resetFloor_pos M) (Real.exp_pos _)
  have hf : resetFloor M ≤ 1 := by
    unfold resetFloor
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)
  have he : a ≤ 1 := (div_le_iff₀ (Real.exp_pos _)).mpr (by
    rw [one_mul]
    exact hf.trans (Real.one_le_exp_iff.mpr zero_le_one))
  have hj := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (show a ^ (L₀^d) ≤ 1 from pow_le_one₀ ha.le he))
    (sub_lt_self (1:ℝ) (pow_pos ha (L₀^d)))
  have hs := (decay_limit ((L₀^d : ℕ) : ℝ) _ (commonRate_pos hk M)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := hs.add (hj.const_mul (2:ℝ))
  rw [mul_zero, add_zero] at hh
  obtain ⟨n,hn,hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  rw [smallEnvelope52, Nat.floor_natCast]
  exact le_of_lt hu

theorem small_quarter52 (hL : 3 ≤ L) (m : Model) (hk : 0 ≤ κ)
    (T : ℝ) (hT : 0 < T) (hu : gibbsDistance d L m.J m.h m.β κ T ≤ 1/4) :
    ∀ Y : Block (Spin (TorusSite d L)), Y.IsHermitian → matrixTrace _ Y = 0 →
      traceNorm (EntryFlow.flow (referenceGen d L m.J m.h m.β κ) T Y) ≤ (1/4) * traceNorm Y := by
  let D := referenceGen d L m.J m.h m.β κ
  let σ := torusGibbs d L m.J m.h m.β
  have hD : IsGKLS D := zero_gen_gkls m.J m.h m.β κ hk
  have hσ : StationaryState D σ := gibbs_stationary hL m.J m.h m.β κ hk
  have hh := (mixingDistance_le_iff D hD σ hσ (1/4) T hT.le).mp hu
  have hp : ∀ ρ, IsState ρ → traceNorm ((flowLinear D T - replacement σ) ρ) ≤ 1/4 := by
    intro ρ hρ
    rw [LinearMap.sub_apply, flowLinear_apply, replacement_state σ ρ hρ]
    exact hh ρ hρ
  intro Y hy ht
  have h := traceless_bound _ _ hp Y hy ht
  rw [LinearMap.sub_apply, flowLinear_apply, replacement_apply, ht, zero_smul, sub_zero] at h
  exact h

end
end IsingStability.Stopped.Family48

/-! Small tori and the all-size conclusion for a single fixed test. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
variable {d L L₀ : ℕ} {κ M : ℝ} {F : Set Model} {m : Model}

/-- Equation (6.9). The bound also applies to the upper endpoint L = L₀. -/
theorem small_distance52 (hk : 0 ≤ κ) (u : UniformDephasing d κ F M) (hm : m ∈ F)
    (hL : 3 ≤ L) (hs : L ≤ L₀) (t : ℝ) (ht : 0 ≤ t) :
    gibbsDistance d L m.J m.h m.β κ t ≤ smallEnvelope52 d L₀ κ M t := by
  refine (quantum_from_tv52 hk u hm hL t ht _
    (small_classical hL hs (u.bound m hm) t ht)).trans ?_
  have hn : ((L^d : ℕ) : ℝ) ≤ ((L₀^d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left hs d
  exact add_le_add (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le) le_rfl

/-- The time is chosen before the model and size, even for an empty size interval. -/
theorem small_family52 (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (L₀ : ℕ) (hL₀ : 0 < L₀) (B : ℝ) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ smallEnvelope52 d L₀ κ M T ≤ 1/4 ∧
      0 < 1 / (4 * T * ((L₀^d : ℕ) : ℝ) * B) ∧ 0 < Real.log 2 / T ∧
      ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L → L < L₀ → ∀ ε : ℝ, 0 ≤ ε →
        ε ≤ 1 / (4 * T * ((L₀^d : ℕ) : ℝ) * B) →
        AllPerturbations d L m.J m.h m.β κ ε B 4 (Real.log 2 / T) := by
  obtain ⟨T,hT,hu⟩ := small_time52 d L₀ M hk
  refine ⟨T,hT,hu,by positivity,div_pos (Real.log_pos (by norm_num)) hT,?_⟩
  intro m hm L hL hs ε he he'
  have hq := small_quarter52 hL m hk T hT ((small_distance52 hk u hm hL hs.le T hT.le).trans hu)
  have hp : 0 < L := by omega
  have hn : ((L^d : ℕ) : ℝ) ≤ ((L₀^d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left hs.le d
  refine fixed_perturb_mixing hL m.J m.h m.β κ hk B hB T hT hq ε he (he'.trans ?_)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hB.le)

/-- Theorem 5.1 with any permitted comparison side, including equality at one quarter. -/
theorem criterion_side52 (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (B : ℝ) (hB : 0 < B) (T : ℕ) (hT : 1 ≤ T)
    (R : ℕ) (hr : R = originalSlope d κ B * T) (b : ℕ) (hb : 2*R+3 ≤ b) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ m ∈ F, comparisonTest52 d R b (by omega) κ M T m ≤ 1/4 →
      ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        SizeEstimate d L m.J m.h m.β κ B ε c := by
  obtain ⟨T₀,_,_,hes,hcs,small⟩ := small_family52 hk u (2*R+3) (by omega) B hB
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have ht0 := zero_lt_one.trans_le ht
  have hel := original_threshold_pos d R κ B T hk hB ht0
  have hcl := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) ht0
  refine ⟨_,_,lt_min hes hel,lt_min hcs hcl,?_⟩
  intro m hm hpass L hL ε he hε
  by_cases hs : L < 2*R+3
  · have hp : 0 < L := by omega
    have hn : (1:ℝ) ≤ ((L^d : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero d hp.ne')
    exact allPerturbations_mono d L m.J m.h m.β κ ε B (by norm_num : (0:ℝ) ≤ 4)
      (by linarith only [hn]) (min_le_left _ _) (small m hm L hL hs ε he (le_min_iff.mp hε).1)
  · exact allPerturbations_mono d L m.J m.h m.β κ ε B
      (by positivity : (0:ℝ) ≤ 8 * ((L^d : ℕ) : ℝ)) le_rfl (min_le_right _ _)
      (common_criterion52 u hm hk hd R hb B hB T ht (by exact_mod_cast hr) hpass
        L (le_of_not_gt hs) ε he (le_min_iff.mp hε).2)

/-- No covering argument. The witnesses are shared by all models passing this test. -/
theorem criterion52 (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (B : ℝ) (hB : 0 < B) (T : ℕ) (hT : 1 ≤ T)
    (R : ℕ) (hr : R = originalSlope d κ B * T) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ m ∈ F, familyTest52 d R κ M T m < 1/4 →
      ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        SizeEstimate d L m.J m.h m.β κ B ε c := by
  obtain ⟨ε₀,c,he,hc,hp⟩ := criterion_side52 hd hk u B hB T hT R hr (2*R+3) le_rfl
  exact ⟨ε₀,c,he,hc,fun n hn hpass => hp n hn hpass.le⟩

/-- Choose the common deficit bound before the budget, test, and passing model. -/
theorem from_bounded52 (hd : 0 < d) (hk : 0 ≤ κ) (hb : Bounded d F) :
    ∃ M : ℝ, UniformDephasing d κ F M ∧ ∀ B : ℝ, 0 < B → ∀ T : ℕ, 1 ≤ T →
      ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ m ∈ F,
        familyTest52 d (originalSlope d κ B * T) κ M T m < 1/4 →
        ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
          SizeEstimate d L m.J m.h m.β κ B ε c := by
  obtain ⟨M,u⟩ := uniform_dephasing hk hb
  exact ⟨M,u,fun B hB T hT => criterion52 hd hk u B hB T hT _ rfl⟩

end
end IsingStability.Stopped.Family48
