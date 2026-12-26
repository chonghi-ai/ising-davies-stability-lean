import Exhaust26Product

/-! # Every fixed infinite-intensity Borel set has infinite Poisson mass almost surely -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
namespace Schedule
variable {d : ℕ} {J h β : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}
    {A : Set (Point d)}

omit [IsProbabilityMeasure μ] in
theorem PoissonInput.single_mass (hP : PoissonInput μ M)
    (ha : MeasurableSet A) (hf : intensity d A ≠ ⊤) (k : ℕ) :
    μ {ω | M ω A = k} = ENNReal.ofReal (poissonWeight (intensity d A).toReal k) := by
  simpa using hP.2 Unit (fun _ => A) (fun _ => ha)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => hf) (fun _ => k)

theorem trunc_small (A : Set (Point d)) (n : ℕ) :
    intensity d (trunc A n) ≠ ⊤ :=
  ne_top_of_le_ne_top (cellBox_finite d n (horizon n)) (measure_mono Set.inter_subset_right)

theorem trunc_grows (hi : intensity d A = ⊤) :
    Tendsto (fun n => (intensity d (trunc A n)).toReal) atTop atTop := by
  have ht := trunc_limit A _ (intensity_zero d)
  rw [hi] at ht
  apply tendsto_atTop.mpr
  intro b
  have hpos : 0 ≤ max b 0 := le_max_right _ _
  filter_upwards [ht.eventually (eventually_gt_nhds
    (ENNReal.ofReal_lt_top (r := max b 0)))] with n hn
  exact (le_max_left b 0).trans
    ((ENNReal.ofReal_lt_iff_lt_toReal hpos (trunc_small A n)).mp hn).le

theorem trunc_mass_zero (hi : intensity d A = ⊤) (k : ℕ) :
    Tendsto (fun n => ENNReal.ofReal (poissonWeight (intensity d (trunc A n)).toReal k))
      atTop (𝓝 0) := by
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (trunc_grows hi)).div_const (k.factorial : ℝ)
  rw [zero_div] at ht
  simpa only [Function.comp_def,poissonWeight,mul_comm,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal ht

theorem PoissonInput.infinite_mass (hP : PoissonInput μ M)
    (ha : MeasurableSet A) (hi : intensity d A = ⊤) : ∀ᵐ ω ∂μ, M ω A = ⊤ := by
  have hbound (m : ℕ) : ∀ᵐ ω ∂μ, ¬ (M ω A < (m : ℝ≥0∞)) := by
    rw [ae_iff]
    simp only [not_not]
    let E (n k : ℕ) := {ω | M ω (trunc A n) = k}
    have ht := tendsto_finsetSum (Finset.range m) (fun k _ => trunc_mass_zero hi k)
    rw [Finset.sum_const_zero] at ht
    refine le_bot_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
    have hh : {ω | M ω A < (m : ℝ≥0∞)} ≤ᵐ[μ] ⋃ k ∈ Finset.range m, E n k := by
      filter_upwards [hP.integer (trunc_meas ha n) (trunc_small A n)] with ω hω
      intro hx
      let k := ⌊(M ω (trunc A n)).toReal⌋₊
      have hk : M ω (trunc A n) = k := hω
      have hl : (k : ℝ≥0∞) < m := hk ▸
        (measure_mono (μ := M ω) (show trunc A n ⊆ A from Set.inter_subset_left)).trans_lt hx
      exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by exact_mod_cast hl),hk⟩
    refine (measure_mono_ae hh).trans
      ((measure_biUnion_finset_le _ (E n)).trans_eq (Finset.sum_congr rfl fun k _ => ?_))
    exact hP.single_mass (trunc_meas ha n) (trunc_small A n) k
  filter_upwards [ae_all_iff.mpr hbound] with ω hω
  by_contra hn
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hn
  exact hω m hm

theorem points_infinite (S : Schedule d J h β) (hP : PoissonInput (common d) S.points)
    (ha : MeasurableSet A) (hi : intensity d A = ⊤) :
    ∀ᵐ ω ∂common d, S.points ω A = ⊤ :=
  hP.infinite_mass ha hi

end Schedule
end ClockGrid
end
end IsingStability.Stopped
