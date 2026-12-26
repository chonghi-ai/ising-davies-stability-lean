import InitialOscillation
import DriveSupport

/-!
# Sharpness of the forcing coefficient in Lemma 3.4(b)

Use a genuine one-site Hamiltonian perturbation of weight two.
For every positive strength the initial Z oscillation of the test
observable is zero and its source has norm 4ε. Testing arbitrarily
short positive times proves necessity, even for the undamped
integral. The converse already holds for the discounted integral.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) (i : TorusSite d L)

def drivenObservable : EndBlock (Spin (TorusSite d L)) :=
  observableDual (familyGen J h β κ ε (driveSupport i) (driveK i) Finset.univ)

theorem drive_initial_defect (he : 0 ≤ ε) :
    ‖spinDefect (drivenObservable J h β κ ε i) i true (spinZ i)‖ = ε * 4 := by
  rw [drivenObservable, dephasing_defect_eq, Fintype.sum_unique, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg he, drive_attains]

theorem drive_initial_rate (he : 0 ≤ ε) :
    Tendsto (fun t => fullZ i (EntryFlow.flow (drivenObservable J h β κ ε i) t (spinZ i)) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (ε * 4)) := by
  rw [← drive_initial_defect J h β κ ε i he]
  exact initial_fullZ _ i _ (spinZ_Z i i)

variable (hL : 3 ≤ L) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 < ε)

include hL hJ hβ hk he in
theorem dephasing_kernel_sharp (k : ℝ → ℝ → ℝ) (hc : ∀ T, Continuous (k T))
    (hkern : ∀ T, 0 ≤ T → ∀ t ∈ Set.Icc 0 T,
      decayKernel (dephasingRate d J h β κ) T t ≤ k T t ∧ k T t ≤ 1)
    (c : ℝ) :
    (∀ T : ℝ, 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
      let D := drivenObservable J h β κ ε i
      totalZ (EntryFlow.flow D T O) ≤
        Real.exp (-(dephasingRate d J h β κ)*T) * totalZ O +
        c * (ε * 2) * taggedIntegral T (fun s => k T s * totalQ (EntryFlow.flow D s O))) ↔
      1 ≤ c := by
  let D := drivenObservable J h β κ ε i
  constructor
  · intro hh
    have hl : ε * 4 ≤ (max c 0 * (ε*2)) * 2 := by
      rw [← drive_initial_defect J h β κ ε i he.le]
      apply initial_forcing_test
      intro T hT
      have hu := hh T hT.le (spinZ i) (spinZ_hermitian i)
      dsimp only at hu
      rw [totalZ_spinZ, mul_zero, zero_add] at hu
      let q := fun s => totalQ (EntryFlow.flow D s (spinZ i))
      have hq : Continuous q := flow_totalQ_cont _ _
      have hi := continuous_hasTaggedIntegral _ ((hc T).mul hq) T hT.le
      have hn : 0 ≤ taggedIntegral T (fun s => k T s * q s) := by
        have hn' := (hasTaggedIntegral_const T (0:ℝ)).mono_real hi hT.le
          (fun s hs => mul_nonneg ((Real.exp_pos _).le.trans (hkern T hT.le s hs).1)
            (totalQ_nonneg _))
        rw [smul_zero] at hn'
        exact hn'
      have hle := hi.mono_real (continuous_hasTaggedIntegral _ hq T hT.le) hT.le
        (fun s hs => mul_le_of_le_one_left (totalQ_nonneg _) (hkern T hT.le s hs).2)
      exact hu.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity)) hle hn (by positivity))
    have hcm : 1 ≤ max c 0 := by
      apply le_of_mul_le_mul_right _ he
      linarith only [hl]
    exact (le_max_iff.mp hcm).resolve_right (by norm_num)
  · intro hc1 T hT O _
    have hu := (dephasing_bounds J h β κ ε (driveSupport i) (driveK i) hL hJ hβ hk
      he.le (drive_gkls i) 2 (by norm_num) (drive_weight i) T hT O).2
    have hi := continuous_hasTaggedIntegral _ ((hc T).mul (flow_totalQ_cont O D)) T hT
    have hle := hu.weightedIntegral.mono_real hi hT
      (fun s hs => mul_le_mul_of_nonneg_right (hkern T hT s hs).1 (totalQ_nonneg _))
    have hn := tagged_nonneg T hT _ ((decayKernel_cont (dephasingRate d J h β κ) T).mul
      (flow_totalQ_cont O D)) (fun _ => mul_nonneg (Real.exp_pos _).le (totalQ_nonneg _))
    exact hu.weighted.trans (add_le_add le_rfl (mul_le_mul
      (le_mul_of_one_le_left (by positivity) hc1) hle hn (by have := zero_le_one.trans hc1; positivity)))

include hL hJ hβ hk he in
theorem dephasing_sharp (c : ℝ) :
    (∀ T : ℝ, 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
      let D := drivenObservable J h β κ ε i
      totalZ (EntryFlow.flow D T O) ≤ Real.exp (-(dephasingRate d J h β κ)*T) * totalZ O +
        c * (ε * 2) * taggedIntegral T (fun s => totalQ (EntryFlow.flow D s O))) ↔
      1 ≤ c := by
  have ha := dephasingRate_pos d J h β κ hk
  simpa only [one_mul] using dephasing_kernel_sharp J h β κ ε i hL hJ hβ hk he
    (fun _ _ => 1) (fun _ => continuous_const) (fun _ _ _ ht =>
      ⟨Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ha.le) (sub_nonneg.mpr ht.2)), le_rfl⟩) c

include hL hJ hβ hk he in
theorem dephasing_weighted_sharp (c : ℝ) :
    (∀ T : ℝ, 0 ≤ T → ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
      let D := drivenObservable J h β κ ε i
      totalZ (EntryFlow.flow D T O) ≤ Real.exp (-(dephasingRate d J h β κ)*T) * totalZ O +
        c * (ε * 2) * taggedIntegral T (fun s =>
          Real.exp (-(dephasingRate d J h β κ)*(T-s)) * totalQ (EntryFlow.flow D s O))) ↔
      1 ≤ c := by
  have ha := dephasingRate_pos d J h β κ hk
  exact dephasing_kernel_sharp J h β κ ε i hL hJ hβ hk he _ (decayKernel_cont _)
    (fun _ _ _ ht => ⟨le_rfl, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) (sub_nonneg.mpr ht.2))⟩) c

end
end IsingStability.Stopped
