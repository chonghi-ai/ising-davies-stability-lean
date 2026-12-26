import ClockPathLaw

/-! # The binned process is measurable in the completion, even without time independence -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Paths Ω d J h β}

theorem null_of_complement_mass [IsProbabilityMeasure μ] (E : Set Ω)
    (hc : μ E + μ Eᶜ = 1) : NullMeasurableSet E μ := by
  let B := (toMeasurable μ Eᶜ)ᶜ
  have hb : NullMeasurableSet B μ := (measurableSet_toMeasurable μ Eᶜ).compl.nullMeasurableSet
  have hsub : B ⊆ E := by
    intro t ht
    by_contra h
    exact ht (subset_toMeasurable μ Eᶜ h)
  have he : μ E = μ B := by
    unfold B
    rw [measure_compl (measurableSet_toMeasurable μ Eᶜ) (measure_ne_top _ _),
      measure_univ, measure_toMeasurable, ← hc, ENNReal.add_sub_cancel_right (measure_ne_top μ Eᶜ)]
  exact hb.congr (ae_eq_of_subset_of_measure_ge hsub he.le hb (measure_ne_top _ _))

theorem mass_total_event {A : Type} {p : A → ℝ} (h : HasSum p 1) :
    pushMass (fun _ => True) p True = 1 := by
  exact (pushMass_indicator (fun _ => True) p h.summable True).unique (by simpa using h)

theorem mass_complement_event {A : Type} {p : A → ℝ} (h : HasSum p 1) (F : A → Prop) :
    pushMass F p True + pushMass (fun w => ¬ F w) p True = 1 := by
  have ha := (pushMass_indicator F p h.summable True).add
    (pushMass_indicator (fun w => ¬ F w) p h.summable True)
  apply ha.unique
  refine h.congr_fun fun w => ?_
  by_cases he : F w <;> simp [he]

theorem HeatLaw.probability (hp : HeatLaw μ P) : IsProbabilityMeasure μ := by
  have : Nonempty (ClockCube d 0) := ⟨clockCentre d 0⟩
  have h := clockRecordWeight_one _ (ClockCube d 0) (clockBins_bounds d J h β)
    (heatThresholds_one _) origin.property
  have ht := hp.words 0 origin (fun _ => True)
  rw [mass_total_event h, ENNReal.ofReal_one] at ht
  exact ⟨ht⟩

theorem HeatLaw.word_null (hp : HeatLaw μ P) (R : ℕ) (x : Span)
    (F : Record d J h β R → Prop) :
    NullMeasurableSet {t | F (P R t x).1} μ := by
  have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
  let := hp.probability
  have hmass := clockRecordWeight_one _ (ClockCube d R) (clockBins_bounds d J h β)
    (heatThresholds_one _) x.property
  have hn : 0 ≤ clockRecordWeight (A := ClockCube d R) (clockBins d J h β) x.val :=
    clockRecordWeight_nonneg _ (clockBins_bounds _ _ _ _) x.property
  apply null_of_complement_mass
  change _ + μ {t | ¬F (P R t x).1} = _
  rw [hp.words R x F, hp.words R x (fun w => ¬F w),
    ← ENNReal.ofReal_add (pushMass_nonneg _ hn _) (pushMass_nonneg _ hn _),
    mass_complement_event hmass F, ENNReal.ofReal_one]

theorem HeatLaw.shot_null (hp : HeatLaw μ P) (hd : 0 < d) (R : ℕ) (x : Span)
    (F : Shot d J h β R → Prop) :
    NullMeasurableSet {t | F (P R t x)} μ := by
  let A (U : ℕ) (hr : R ≤ U) := {t | ¬reach hr (P U t x).1 ∧ F (predict hr (P U t x).1)}
  have hm : NullMeasurableSet (⋃ U, ⋃ hr : R ≤ U, A U hr) μ :=
    NullMeasurableSet.iUnion fun U => NullMeasurableSet.iUnion fun hr =>
      hp.word_null U x (fun w => ¬reach hr w ∧ F (predict hr w))
  have ha : ∀ᵐ t ∂μ, ∀ U, ∀ hr : R ≤ U, ¬reach hr (P U t x).1 →
      P R t x = predict hr (P U t x).1 :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hr => hp.prediction hr x
  apply hm.congr
  filter_upwards [ha,hp.forced hd R x] with t ht hf
  simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U,hr,hc,hF⟩
    rwa [ht U hr hc]
  · intro hF
    obtain ⟨U,hr,hc⟩ := hf
    exact ⟨U,hr,hc,(ht U hr hc) ▸ hF⟩

theorem HeatLaw.joint_null (hp : HeatLaw μ P) (hd : 0 < d)
    {I : Type} [Fintype I] (r : I → ℕ) (x : I → Span)
    (F : (∀ i, Shot d J h β (r i)) → Prop) :
    NullMeasurableSet {t | F (fun i => P (r i) t (x i))} μ := by
  let E (w : {y // F y}) := ⋂ i, {t | P (r i) t (x i) = w.val i}
  have he : {t | F (fun i => P (r i) t (x i))} = ⋃ w, E w := by
    ext t
    constructor
    · intro ht
      exact Set.mem_iUnion.mpr ⟨⟨_,ht⟩, Set.mem_iInter.mpr fun _ => rfl⟩
    · intro h
      obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
      change F (fun i => P (r i) t (x i))
      rw [show (fun i => P (r i) t (x i)) = w.val from
        funext fun i => (Set.mem_iInter.mp hw i)]
      exact w.property
  rw [he]
  exact NullMeasurableSet.iUnion fun w => NullMeasurableSet.iInter fun i =>
    hp.shot_null hd (r i) (x i) (fun y => y = w.val i)
end ClockGrid
end
end IsingStability.Stopped
