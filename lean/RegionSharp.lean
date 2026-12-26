import RegionEmpty
import CoherentBoundary
import HeatEigen

/-! # Sharpness of the regional dephasing coefficient at every time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical

theorem region_eigen_flow {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U) (M : Block U)
    (r : ℝ) (he : D M = r • M) (t : ℝ) : flowLinear D t M = Real.exp (r*t) • M := by
  have hp (n : ℕ) : (D ^ n) M = (r^n) • M := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he,smul_smul,pow_succ]
  ext i j
  rw [Matrix.smul_apply,Real.exp_eq_exp_ℝ]
  apply (EntryFlow.hasSum D t M i j).unique
  refine ((NormedSpace.expSeries_div_hasSum_exp (r*t)).smul_const (M i j)).congr_fun fun n => ?_
  simp only [hp, Matrix.smul_apply, smul_smul,mul_pow]
  rw [mul_comm (r^n),mul_div_right_comm]

variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))

variable (hd : 0 < d) (hl : 3 ≤ L) (ha : A.card = 1)
include hd hl ha

theorem singleton_inactive : activeSites A = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  have h := Finset.card_le_card ((mem_activeSites A i).mp hi)
  rw [closedNbr_card hl,ha] at h
  omega

theorem singleton_generator (M : Block (Spin ↥A)) :
    regionSubsystem J h β κ A M = (-(2*κ)) • (M - regionXi J h β A id M) := by
  obtain ⟨a,ha'⟩ := Finset.card_eq_one.mp ha
  let k : ↥A := ⟨a,ha'.symm ▸ Finset.mem_singleton_self a⟩
  have hu (i : ↥A) : i = k := Subtype.ext (show i.val = a by
    exact Finset.mem_singleton.mp ((congrArg (fun s => i.val ∈ s) ha').mp i.property))
  have he := singleton_inactive A hd hl ha
  have hz := empty_regionSubsystem J h β A he
  rw [regionSubsystem,zero_smul,add_zero] at hz
  rw [regionSubsystem,hz,zero_add,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
    (fun i _ hne => (hne (hu i)).elim),LinearMap.smul_apply,dissipator_Z,
    (empty_regionXi J h β A he M).1,fullPinch_eq_diag]
  change κ • (spinAd k true M - M) = _
  ext σ τ
  rw [Matrix.smul_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.sub_apply,spinAd_Z_apply]
  by_cases hs : σ k = τ k
  · have heq : σ = τ := funext fun i => by rw [hu i,hs]
    subst τ
    simp
  · have hn : σ ≠ τ := fun e => hs (congrFun e k)
    rw [ite_eq_right hs,Matrix.diagonal_apply_ne _ hn]
    simp
    ring

theorem singleton_distance (hk : 0 < κ) (t : ℝ) (ht : 0 ≤ t) :
    mixingDistance (flowLinear (regionSubsystem J h β κ A)) (regionXi J h β A id) t =
      Real.exp (-(2*κ)*t) := by
  have hz := singleton_inactive A hd hl ha
  have hr := proposition_71 J h β κ A hl hk
  refine le_antisymm ?_ ?_
  · simpa only [ha,Nat.cast_one,one_mul,empty_frozenWorst J h β A hz t ht,
      mul_zero,add_zero] using (hr.distance t ht).2
  let D := regionSubsystem J h β κ A
  let X := regionXi J h β A id
  let ρ := coherentBoundary J h β A (fun _ => true) (fun _ => false)
  obtain ⟨a,ha'⟩ := Finset.card_eq_one.mp ha
  have hw : ∃ k ∈ A \ activeSites A, (fun _ => true) k ≠ (fun _ => false) k :=
    ⟨a,by rw [hz,ha']; simp,by simp⟩
  obtain ⟨hs,hn⟩ := coherentBoundary_norm J h β A (fun _ => true) (fun _ => false) hw
  have hnorm : traceNorm (ρ - X ρ) = 1 := by
    unfold X
    rw [(empty_regionXi J h β A hz ρ).1]
    exact hn
  have he : D (ρ - X ρ) = (-(2*κ)) • (ρ - X ρ) := by
    rw [singleton_generator J h β κ A hd hl ha,map_sub,hr.projection.idem ρ hs,sub_self,sub_zero]
  have hlower := mixing_test _ _ (gkls_semigroup D (regionSubsystem_gkls J h β κ A hk.le))
    hr.projection t ht ρ hs
  have hfix : flowLinear D t (X ρ) = X ρ := hr.projection.left t ht ρ hs
  have hf := region_eigen_flow D (ρ - X ρ) _ he t
  rw [map_sub,hfix] at hf
  change traceNorm (flowLinear D t ρ - X ρ) ≤ _ at hlower
  rw [hf,traceNorm_smul,hnorm,mul_one,abs_of_pos (Real.exp_pos _)] at hlower
  exact hlower

end
end IsingStability.Stopped

