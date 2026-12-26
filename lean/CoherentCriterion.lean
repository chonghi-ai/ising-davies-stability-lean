import CoherentBoundary
import MaskComm

/-! # Necessity of the common field for the explicit coherent state

Test the stationary equation against the all-ones matrix. A mismatch
produces strictly negative total derivative, even when β = 0.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (A : Finset (TorusSite d L))
variable (τ υ : Spin (TorusSite d L))

private def allEntries : Block (Spin ↥A) := Matrix.of fun _ _ => 1

private theorem allEntries_site (i : ↥(activeSites A)) (σ ν : Spin ↥A) :
    let r := (observableDual (activeGenerator J h β A i) (allEntries A) σ ν).re
    r ≤ 0 ∧ (regionLoss J h A i σ ≠ regionLoss J h A i ν → r < 0) := by
  dsimp only
  rw [mask_active_entry]
  split
  · next he =>
    rw [he.2,add_self_div_two]
    simp [allEntries]
  · have hp := half_pos (add_pos (isingRate_pos β (regionLoss J h A i σ))
      (isingRate_pos β (regionLoss J h A i ν)))
    simp only [allEntries, Matrix.of_apply,zero_sub,Complex.neg_re,Complex.real_smul,mul_one,
      Complex.ofReal_re]
    exact ⟨(neg_lt_zero.mpr hp).le,fun _ => neg_lt_zero.mpr hp⟩

private theorem allEntries_region (σ ν : Spin ↥A) :
    let r := (observableDual (regionSubsystem J h β 0 A) (allEntries A) σ ν).re
    r ≤ 0 ∧ ((∃ i, regionLoss J h A i σ ≠ regionLoss J h A i ν) → r < 0) := by
  dsimp only
  simp only [regionSubsystem,zero_smul,add_zero,dual_sum,sum_at,Matrix.sum_apply,Complex.re_sum]
  have hl := fun i (_ : i ∈ Finset.univ) => (allEntries_site J h β A i σ ν).1
  refine ⟨Finset.sum_nonpos hl,?_⟩
  rintro ⟨i,hi⟩
  exact Finset.sum_neg' hl ⟨i,Finset.mem_univ _,(allEntries_site J h β A i σ ν).2 hi⟩

private theorem joined_field (x : Spin ↥(activeSites A)) :
    regionField A (regionJoin A τ x) = frozenField (activeSites A) τ := by
  refine frozenField_of_boundary _ _ A ?_
  intro k hk
  obtain ⟨ha,hi⟩ := Finset.mem_sdiff.mp hk
  rw [regionExtend_mem A _ ⟨k,ha⟩,regionJoin_boundary _ _ _ _ hi]

theorem coherentBoundary_mismatch (hJ : 0 < J)
    (hf : frozenField (activeSites A) τ ≠ frozenField (activeSites A) υ) :
    regionSubsystem J h β 0 A (coherentBoundary J h β A τ υ) ≠ 0 := by
  intro hs
  let D := regionSubsystem J h β 0 A
  let Y := observableDual D (allEntries A)
  have he : (matrixTrace _ (coherentBoundary J h β A τ υ * Y)).re = 0 := by
    rw [show Y = observableDual D (allEntries A) from rfl,
      ← observableDual_trace D (regionSubsystem_gkls _ _ _ _ _ le_rfl),hs]
    simp
  have hi : ∃ i, frozenField (activeSites A) τ i ≠ frozenField (activeSites A) υ i :=
    Function.ne_iff.mp hf
  obtain ⟨i,hi⟩ := hi
  simp only [coherentBoundary_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.add_mul,map_sum,map_smul,
    map_add,matrixTrace_single_mul,Complex.re_sum,Complex.add_re,Complex.smul_re,smul_eq_mul] at he
  apply ne_of_lt _ he
  refine Finset.sum_neg (fun x _ => ?_) Finset.univ_nonempty
  let u := regionJoin A τ x
  let v := regionJoin A υ x
  have hi' : regionLoss J h A i u ≠ regionLoss J h A i v :=
    regionLoss_ne_field J h A i u v hJ (by simp [u,v,regionInside_join])
      (by simpa only [u,v,joined_field] using hi)
  refine mul_neg_of_pos_of_neg (half_pos (frozenGibbs_pos _ _ _ _ _ _)) ?_
  exact add_neg_of_nonpos_of_neg (add_nonpos (allEntries_region J h β A u u).1
    (allEntries_region J h β A v v).1) (add_neg_of_nonpos_of_neg
       (allEntries_region J h β A v u).1 ((allEntries_region J h β A u v).2 ⟨i,hi'⟩))

theorem coherentBoundary_stationary_iff (hl : 3 ≤ L) (hJ : 0 < J)
    (hne : ∃ k ∈ A \ activeSites A, τ k ≠ υ k) :
    StationaryState (regionSubsystem J h β 0 A) (coherentBoundary J h β A τ υ) ↔
      frozenField (activeSites A) τ = frozenField (activeSites A) υ := by
  exact ⟨fun hs => by
    by_contra hn
    exact coherentBoundary_mismatch J h β A τ υ hJ hn ((stationary_iff_generator _ _).mp hs).2,
    fun hf => coherentBoundary_stationary J h β A τ υ hl hf hne⟩

end
end IsingStability.Stopped

