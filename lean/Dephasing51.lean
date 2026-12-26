import Necessity50
import Lemma34

/-!
# The common dephasing rate for a family (v4, Lemma 3.4)

In the original signed field, the two sector floors are the two
polarised flip rates. Their sum is independent of the sign of h.
Only the evolving difference is odd. The forcing is an arbitrary block.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

def resetFloor (M : ℝ) : ℝ := (1 + Real.exp (2 * M))⁻¹

def commonRate (κ M : ℝ) : ℝ := 2 * κ + resetFloor M / 2

theorem resetFloor_pos (M : ℝ) : 0 < resetFloor M := by
  unfold resetFloor
  positivity

theorem resetFloor_anti : Antitone resetFloor := by
  intro x y h
  unfold resetFloor
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num))) _)

theorem commonRate_pos {κ : ℝ} (hk : 0 ≤ κ) (M : ℝ) : 0 < commonRate κ M :=
  add_pos_of_nonneg_of_pos (by positivity) (half_pos (resetFloor_pos M))

/-- false is the minus sector, true the plus sector. -/
def sectorRate (d : ℕ) (m : Model) (b : Bool) : ℝ :=
  resetFloor (2 * (d:ℝ) * K m + m.β * (spinSign b * m.h))

def pairedRate (d : ℕ) (m : Model) (κ : ℝ) : ℝ :=
  2 * κ + (sectorRate d m false + sectorRate d m true) / 2

variable {d L : ℕ} {κ M : ℝ} {m : Model}

/-- At the two extreme neighbours the sector floors are attained. -/
theorem sector_polar (hL : 3 ≤ L) (m : Model) (i : TorusSite d L) (b : Bool) :
    sectorRate d m b = isingRate m.β (torusLoss m.J m.h i (fun _ => b)) := by
  simp only [sectorRate, resetFloor, K, torusLoss, graphField, Finset.sum_const,
    torusNbr_card hL, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, isingRate]
  congr 3
  cases b <;> simp only [spinSign, isingLoss, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem sector_lower (hL : 3 ≤ L) (m : Model) (i : TorusSite d L)
    (σ : Spin (TorusSite d L)) :
    sectorRate d m (σ i) ≤ isingRate m.β (torusLoss m.J m.h i σ) := by
  rw [sector_polar hL m i, torusLoss, torusLoss, isingRate_loss, isingRate_loss]
  have mono := torusProb_mono m.J m.h m.β m.hJ.le m.hb i
  cases e : σ i
  · exact mono (show (fun _ => false) ≤ σ from fun _ => Bool.false_le _)
  · exact sub_le_sub_left (mono (show σ ≤ (fun _ => true) from fun _ => Bool.le_true _)) 1

/-- Reversing the field exchanges the sectors. The larger rate is the
normalised p(0), and the smaller rate is the old single-model floor. -/
theorem sector_sum (d : ℕ) (m : Model) :
    sectorRate d m false + sectorRate d m true =
      resetFloor (deficit d m) + rateFloor d m.J m.h m.β := by
  have hsmall : rateFloor d m.J m.h m.β = resetFloor (2 * (d:ℝ) * K m + H m) := by
    unfold rateFloor resetFloor K H
    congr 3
    ring
  rw [hsmall]
  unfold sectorRate deficit H
  rcases le_total 0 m.h with h|h
  · simp only [abs_of_nonneg h, spinSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      one_mul, mul_neg, sub_eq_add_neg]
  · rw [abs_of_nonpos h, add_comm (resetFloor _) (resetFloor _)]
    simp only [spinSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul,
      mul_neg, sub_eq_add_neg, neg_neg]

theorem common_le_paired (κ : ℝ) (hm : deficit d m ≤ M) :
    commonRate κ M ≤ pairedRate d m κ := by
  rw [commonRate, pairedRate, sector_sum]
  exact add_le_add_right (div_le_div_of_nonneg_right
    ((resetFloor_anti hm).trans (le_add_of_nonneg_right (rateFloor_pos _ _ _ _).le))
    (by norm_num)) _

/-- At the paired rate this is the sector remainder. Lowering the rate
adds half the difference to each diagonal entry. -/
def sectorDamping (m : Model) (κ α : ℝ) (i : TorusSite d L)
    (σ : Spin (TorusSite d L)) : ℝ :=
  (isingRate m.β (torusLoss m.J m.h i σ) - sectorRate d m (σ i)) / 2 +
    (pairedRate d m κ - α) / 2

theorem sectorDamping_nonneg (hL : 3 ≤ L) (m : Model) (κ α : ℝ)
    (ha : α ≤ pairedRate d m κ) (i : TorusSite d L) (σ : Spin (TorusSite d L)) :
    0 ≤ sectorDamping m κ α i σ :=
  add_nonneg (div_nonneg (sub_nonneg.mpr (sector_lower hL m i σ)) (by norm_num))
    (div_nonneg (sub_nonneg.mpr ha) (by norm_num))

open scoped ComplexOrder in
theorem sectorDamping_psd (hL : 3 ≤ L) (m : Model) (κ α : ℝ)
    (ha : α ≤ pairedRate d m κ) (i : TorusSite d L) :
    (Matrix.diagonal (fun σ => (sectorDamping m κ α i σ : ℂ))).PosSemidef :=
  Matrix.PosSemidef.diagonal fun σ =>
    Complex.nonneg_iff.mpr ⟨sectorDamping_nonneg hL m κ α ha i σ, rfl⟩

/-- The odd identity holds algebraically at any rate. Positivity of the
diagonal for the rates used below is a separate estimate. -/
theorem sector_odd (m : Model) (κ α : ℝ) (i : TorusSite d L)
    (g : Block (Spin (TorusSite d L))) (hg : spinAd i true g = -g) :
    let R := Matrix.diagonal (fun σ => (sectorDamping m κ α i σ : ℂ))
    observableDual (torusSiteGen m.J m.h m.β κ i) g =
      -(R * g + g * R) - α • g := by
  dsimp only
  rw [torusSiteGen_odd _ _ _ _ i g hg]
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  by_cases he : σ i = τ i
  · have ha : spinAd i true g σ τ = -g σ τ := by rw [hg, Matrix.neg_apply]
    rw [spinAd_Z_apply, ite_eq_left he] at ha
    rw [neg_eq_self.mp ha.symm]
    simp
  · simp only [siteDamping, sectorDamping, pairedRate, dephasingRate,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    cases hs : σ i <;> cases ht : τ i
    · exact (he (hs.trans ht.symm)).elim
    · ring
    · ring
    · exact (he (hs.trans ht.symm)).elim

end
end IsingStability.Stopped.Family48
/-! Carry the common rate through both parts of Lemma 3.4. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L : ℕ} {κ M : ℝ} {m : Model}
    (hm : deficit d m ≤ M) (hk : 0 ≤ κ) (ε : ℝ) {A : Type}
    (P : A → TorusSite d L → Prop) (G : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (s : Finset A) (hL : 3 ≤ L) (he : 0 ≤ ε)
    (hG : ∀ a, IsGKLS (G a))

/- The source passed to damped_increment is unrestricted. The rate uses
only M and κ, even when the retained terms meet the chosen site. -/
include hm hk hL he hG in
theorem common_increment (i : TorusSite d L) (O : Block (Spin (TorusSite d L)))
    (t η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen m.J m.h m.β κ ε P G s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), fullZ i Y - fullZ i (EntryFlow.flow D (t-r) O) ≤
      r * (‖spinDefect D i true Y‖ - commonRate κ M * fullZ i Y + η) := by
  intro D Y
  let R := (∑ k ∈ Finset.univ.erase i, torusSiteGen m.J m.h m.β κ k) +
    ε • ∑ a ∈ s, onSupport (P a) (G a)
  have hR : IsGKLS R :=
    .add (.sum _ _ fun k _ => torusSiteGen_gkls m.J m.h m.β κ hk k)
      (.scale he (.sum _ _ fun a _ => onSupport_gkls (P a) (hG a)))
  have hs : D = observableDual R + observableDual (torusSiteGen m.J m.h m.β κ i) := by
    rw [← dual_add]
    unfold D R familyGen
    rw [add_right_comm _ _ (torusSiteGen m.J m.h m.β κ i), Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  let g (u : ℝ) := spinAd i true (EntryFlow.flow D u O) - EntryFlow.flow D u O
  refine damped_increment R hR (sectorDamping m κ (commonRate κ M) i)
    (sectorDamping_nonneg hL m κ _ (common_le_paired κ hm) i) (commonRate κ M) g t
    (spinDefect D i true Y) ?_ η hη
  apply (deltaZ_backward_deriv D i O t).congr_deriv
  change -(D (spinAd i true Y - Y) + spinDefect D i true Y) = _
  have hsplit (B : Block (Spin (TorusSite d L))) :
      D B = observableDual R B + observableDual (torusSiteGen m.J m.h m.β κ i) B := by
    rw [hs, LinearMap.add_apply]
  rw [hsplit (spinAd i true Y - Y),
    sector_odd m κ (commonRate κ M) i _ (by rw [map_sub, spinAd_involutive, neg_sub])]
  dsimp only [g, Y]
  abel

/- Part (a) requires no weight budget. -/
include hm hk hL he hG in
theorem common_site (i : TorusSite d L) (hi : ∀ a ∈ s, ¬ P a i)
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) :
    let D := observableDual (familyGen m.J m.h m.β κ ε P G s)
    EntryFlow.flow D T (spinAd i true O - O) =
      spinAd i true (EntryFlow.flow D T O) - EntryFlow.flow D T O ∧
    fullZ i (EntryFlow.flow D T O) ≤ Real.exp (-(commonRate κ M) * T) * fullZ i O := by
  intro D
  refine ⟨family_deltaZ_comm m.J m.h m.β κ ε P G s hG i hi T O, ?_⟩
  have hc (Y) : spinDefect D i true Y = 0 :=
    sub_eq_zero.mpr (familyGen_Z_comm m.J m.h m.β κ ε P G s hG i hi Y).symm
  have hu := damped_decay (commonRate κ M) T hT
    (fun t => fullZ i (EntryFlow.flow D t O)) (flow_fullZ_cont O D i) (by
      intro t _ _ η hη
      have hs := common_increment hm hk ε P G s hL he hG i O t η hη
      dsimp only at hs
      rw [hc, norm_zero] at hs
      exact hs)
  rwa [entryFlow_at_zero] at hu

variable [Fintype A] (B : ℝ) (hB : 0 ≤ B) (hload : WeightBound P (perturbWeight P G) B)
    (O : Block (Spin (TorusSite d L)))

include hm hk hL he hG hload in
theorem common_total_increment (t η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen m.J m.h m.β κ ε P G s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), totalZ Y - totalZ (EntryFlow.flow D (t-r) O) ≤
      r * (ε * B * totalQ Y - commonRate κ M * totalZ Y + η) := by
  intro D Y
  have hs := backward_sum (fun i u => fullZ i (EntryFlow.flow D u O))
    (fun i => ‖spinDefect D i true Y‖ - commonRate κ M * fullZ i Y) t
    (fun i => common_increment hm hk ε P G s hL he hG i O t) η hη
  filter_upwards [hs, eventually_mem_nhdsWithin] with r hr hp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub
    (dephasing_load m.J m.h m.β κ ε P G s he hG B hload Y) le_rfl) le_rfl)
    (le_of_lt (show 0 < r from hp)))

/- Part (b) for any retained family, including the full perturbation. -/
include hm hk hL he hG hB hload in
theorem common_total (T : ℝ) (hT : 0 ≤ T) :
    DephasingBounds (observableDual (familyGen m.J m.h m.β κ ε P G s))
      (commonRate κ M) (ε * B) T O := by
  let D := observableDual (familyGen m.J m.h m.β κ ε P G s)
  let α := commonRate κ M
  have ha : 0 < α := commonRate_pos hk M
  have hi := continuous_hasTaggedIntegral _ (flow_totalQ_cont O D) T hT
  have hw := continuous_hasTaggedIntegral _ ((decayKernel_cont α T).mul
    (flow_totalQ_cont O D)) T hT
  have hu := damped_forcing α T hT _ _ (ε * B) (flow_totalZ_cont O D) (flow_totalQ_cont O D)
    (common_total_increment hm hk ε P G s hL he hG B hload O)
  rw [entryFlow_at_zero] at hu
  refine ⟨hi, hw, hu, hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hw.mono_real hi hT ?_) (mul_nonneg he hB)))⟩
  intro t ht
  exact mul_le_of_le_one_left (totalQ_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr ht.2)))

end
end IsingStability.Stopped.Family48
/-! A single witness chosen before the model, volume, and perturbation. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open scoped ComplexOrder
noncomputable section

structure UniformDephasing (d : ℕ) (κ : ℝ) (F : Set Model) (M : ℝ) : Prop where
  bound : ∀ m ∈ F, deficit d m ≤ M
  positiveFloor : 0 < resetFloor M
  positiveRate : 0 < commonRate κ M
  reset : ∀ m ∈ F, resetFloor M ≤ resetFloor (deficit d m)
  rate : ∀ m ∈ F, commonRate κ M ≤ pairedRate d m κ
  odd : ∀ m ∈ F, ∀ {L : ℕ}, 3 ≤ L → ∀ i : TorusSite d L,
    let R := Matrix.diagonal (fun σ => (sectorDamping m κ (commonRate κ M) i σ : ℂ))
    R.PosSemidef ∧ ∀ g : Block (Spin (TorusSite d L)), spinAd i true g = -g →
      observableDual (torusSiteGen m.J m.h m.β κ i) g =
        -(R * g + g * R) - commonRate κ M • g
  site : ∀ m ∈ F, ∀ {L : ℕ}, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ∀ {A : Type}
    (P : A → TorusSite d L → Prop) (G : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)], (∀ a, IsGKLS (G a)) →
    ∀ (s : Finset A) (i : TorusSite d L), (∀ a ∈ s, ¬ P a i) →
    ∀ T : ℝ, 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)),
      let D := observableDual (familyGen m.J m.h m.β κ ε P G s)
      EntryFlow.flow D T (spinAd i true O - O) =
        spinAd i true (EntryFlow.flow D T O) - EntryFlow.flow D T O ∧
      fullZ i (EntryFlow.flow D T O) ≤ Real.exp (-(commonRate κ M) * T) * fullZ i O
  total : ∀ m ∈ F, ∀ {L : ℕ}, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ∀ {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (G : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)], (∀ a, IsGKLS (G a)) →
    ∀ B : ℝ, 0 ≤ B → WeightBound P (perturbWeight P G) B →
    ∀ (s : Finset A) (T : ℝ), 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)),
      DephasingBounds (observableDual (familyGen m.J m.h m.β κ ε P G s))
        (commonRate κ M) (ε * B) T O

theorem dephasing_at_bound {d : ℕ} {κ M : ℝ} {F : Set Model}
    (hk : 0 ≤ κ) (hM : ∀ m ∈ F, deficit d m ≤ M) : UniformDephasing d κ F M := by
  refine ⟨hM, resetFloor_pos M, commonRate_pos hk M, fun m hm => resetFloor_anti (hM m hm),
    fun m hm => common_le_paired κ (hM m hm), ?_, ?_, ?_⟩
  · intro m hm L hL i
    exact ⟨sectorDamping_psd hL m κ _ (common_le_paired κ (hM m hm)) i,
      sector_odd m κ (commonRate κ M) i⟩
  · intro m hm L hL ε he A P G inst hG s i hi T hT O
    exact common_site (hM m hm) hk ε P G s hL he hG i hi T hT O
  · intro m hm L hL ε he A instA P G inst hG B hB hload s T hT O
    exact common_total (hM m hm) hk ε P G s hL he hG B hB hload O T hT

/-- Lemma 3.4 with a single positive rate for the whole family. -/
theorem uniform_dephasing {d : ℕ} {κ : ℝ} {F : Set Model}
    (hk : 0 ≤ κ) (hb : Bounded d F) : ∃ M : ℝ, UniformDephasing d κ F M := by
  obtain ⟨M,hM⟩ := hb
  exact ⟨M,dephasing_at_bound hk hM⟩

end
end IsingStability.Stopped.Family48
