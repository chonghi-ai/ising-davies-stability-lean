import EventTransfer

/-! # From the law of marked clock observations to the law including spins -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I]

/-- A and B can specify any tests of the actual continuous marks. Only
clock prefixes are probed in the large windows. No spin law is compared. -/
def JointClockTest (μ : Measure Ω) (P : Paths Ω d J h β) (A : Set Ω)
    (ν : Measure Ω') (Q : Paths Ω' d J h β) (B : Set Ω') (x : I → Span) :=
  ∀ᶠ U : ℕ in atTop, ∀ f : (I → Record d J h β U) → Prop,
    μ (A ∩ {t | f (fun i => (P U t (x i)).1)}) = ν (B ∩ {t | f (fun i => (Q U t (x i)).1)})

variable {A : Set Ω} {B : Set Ω'} {x : I → Span}

omit [Fintype I] in
theorem JointClockTest.symm (htest : JointClockTest μ P A ν Q B x) :
    JointClockTest ν Q B μ P A x := htest.mono fun _ hu f => (hu f).symm

theorem HeatLaw.test_screen (hp : HeatLaw μ P) (A : Set Ω) (hr : R ≤ U)
    (x : I → Span) (f : (I → Shot d J h β R) → Prop) :
    μ (A ∩ {t | screen hr f (fun i => (P U t (x i)).1)}) =
    μ (A ∩ {t | (∀ i, ¬reach hr (P U t (x i)).1) ∧ f (fun i => P R t (x i))}) := by
  have h : ∀ᵐ t ∂μ, ∀ i, ¬reach hr (P U t (x i)).1 →
      P R t (x i) = predict hr (P U t (x i)).1 :=
    ae_all_iff.mpr fun i => hp.prediction hr _
  apply measure_congr
  filter_upwards [h] with t ht
  exact and_congr_right fun _ => and_congr_right fun he =>
    (congrArg f (funext fun i => ht i (he i))).symm.to_iff

theorem JointClockTest.le (htest : JointClockTest μ P A ν Q B x) (hd : 0 < d)
    (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (R : ℕ) (f : (I → Shot d J h β R) → Prop) :
    μ (A ∩ {t | f (fun i => P R t (x i))}) ≤ ν (B ∩ {t | f (fun i => Q R t (x i))}) := by
  let F := B ∩ {t | f (fun i => Q R t (x i))}
  have ht : Tendsto (fun m => ν F + ∑ i, ENNReal.ofReal (clockTail d R m (x i).val))
      atTop (𝓝 (ν F)) := by
    have hu := tendsto_finsetSum (Finset.univ : Finset I)
      (fun i _ => ENNReal.tendsto_ofReal (clockTail_tendsto d R (x i).val))
    simpa using (tendsto_const_nhds (x := ν F)).add hu
  apply ge_of_tendsto ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 htest
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N] with m hm hn
  let U := R+d*(R+1)+m
  have hr : R ≤ U := by unfold U; omega
  have he := hN U (by unfold U; omega) (screen hr f)
  rw [hp.test_screen,hq.test_screen] at he
  let C (i : I) := {t | reach hr (P U t (x i)).1}
  have hc := (measure_iUnion_fintype_le μ C).trans
    (Finset.sum_le_sum fun i _ => hp.risk hd hr (x i) m hm (by unfold U; omega))
  have hl := he.le.trans (measure_mono (t := F) fun _ ht => ⟨ht.1,ht.2.2⟩)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hl hc))
  intro t ht
  by_cases hh : ∀ i, ¬reach hr (P U t (x i)).1
  · exact Or.inl ⟨ht.1,hh,ht.2⟩
  push Not at hh
  exact Or.inr (Set.mem_iUnion.mpr hh)

theorem JointClockTest.spins (htest : JointClockTest μ P A ν Q B x) (hd : 0 < d)
    (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (r : I → ℕ)
    (f : (∀ i, Shot d J h β (r i)) → Prop) :
    μ (A ∩ {t | f (fun i => P (r i) t (x i))}) = ν (B ∩ {t | f (fun i => Q (r i) t (x i))}) := by
  let U := Finset.univ.sup r
  have hr : ∀ i, r i ≤ U := fun i => Finset.le_sup (Finset.mem_univ _)
  let g (z : I → Shot d J h β U) := f (fun i => clipAtom _ (clockInclude d (hr i)) (z i))
  refine Eq.trans ?_ ((le_antisymm (htest.le hd hp hq U g) (htest.symm.le hd hq hp U g)).trans ?_)
  · apply measure_congr
    filter_upwards [ae_all_iff.mpr fun i => hp.clip (hr i) (x i)] with t ht
    exact and_congr_right fun _ => (congrArg f (funext ht)).to_iff
  · symm
    apply measure_congr
    filter_upwards [ae_all_iff.mpr fun i => hq.clip (hr i) (x i)] with t ht
    exact and_congr_right fun _ => (congrArg f (funext ht)).to_iff

end ClockGrid
end
end IsingStability.Stopped


