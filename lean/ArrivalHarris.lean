import ArrivalLaw

/-! # Arrival indices, common regularity and identification on the same clocks -/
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

namespace Schedule
variable (S : Schedule d J h β)

variable {ω : Space d}

theorem arrival_rank (hg : S.Good ω) (z : Fin d → ℤ) :
    StrictMono (fun n => S.arrival (z,n) ω.1) ∧
    Tendsto (fun n => S.arrival (z,n) ω.1) atTop atTop := by
  constructor
  · intro n m h
    have hm := (S.arrival_le (S.reached_nonempty hg.1 (z,m)) _).mp le_rfl
    have hn := (S.arrival_le (S.reached_nonempty hg.1 (z,n)) (S.arrival (z,m) ω.1)).mpr
      (lt_trans h hm)
    exact lt_of_le_of_ne hn (fun he => h.ne (congrArg Prod.snd (S.arrival_injective hg.1 hg.2.1 he)))
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (S.localN ω.1 z b)] with n hn
    exact le_of_not_gt fun h =>
      hn.not_gt ((S.arrival_le (S.reached_nonempty hg.1 (z,n)) b).mp h.le)

theorem arrival_count (hg : S.Good ω) (z : Fin d → ℤ) (x : Span) :
    {n | S.arrival (z,n) ω.1 ≤ x} = Set.Iio (S.localN ω.1 z x) := by
  ext n
  exact S.arrival_le (S.reached_nonempty hg.1 (z,n)) x

theorem clean_key (hg : S.Good ω) (k : RingKey d) :
    bin (clockBins d J h β) (heatThresholds_one _) (S.markAt k ω) = S.chosenCell k ω.1 := by
  let R := innerRadius k.1
  let x := S.arrival k ω.1
  have hpos := S.arrival_pos hg.1 hg.2.1 k
  have h₁ := S.timedWord_contains hg.1 hpos.le (innerSite_lattice k.1).symm
    (show S.arrival k ω.1 ∈ Set.Ioc origin x from ⟨hpos,le_rfl⟩)
  rw [S.prefix_eq hg.2.1] at h₁
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h₁
  simp only [Prod.mk.injEq] at hi
  unfold markAt sampler
  apply redraw_bin
  rw [← hi.2.2.1]
  exact hg.2.2.2 R x i

/-- A prescribed binned heat history that reads the given marked measure.
No agreement of spin observations is assumed here. -/
def ReadsHeat (M : Measure (Point d)) (P : Paths Ω d J h β) (t : Ω) :=
  CoherentPath P t ∧ ∀ R x, ∃ l, ReadsPoints M R origin x l ∧
    l.map (discretize J h β) = siteBins (P R t x).1

theorem reads_self (hg : S.Good ω) : ReadsHeat (S.points ω) S.cube ω.1 :=
  ⟨hg.2.2.1.1,fun R x => ⟨S.stream ω R origin x,
    (S.stream_unique hg.1 hg.2.1 R (show origin ≤ x from x.property) _).mpr rfl,
    S.decode_stream hg R x⟩⟩

omit [MeasurableSpace Ω] in
theorem same_external (hg : S.Good ω) {t : Ω} (he : ReadsHeat (S.points ω) P t) :
    ∀ R x, S.cube R ω.1 x = P R t x := by
  apply hg.2.2.1.same_clock he.1
  intro R x
  obtain ⟨l,hl,hp⟩ := he.2 R x
  rw [(S.stream_unique hg.1 hg.2.1 R (show origin ≤ x from x.property) l).mp hl,
    S.decode_stream hg] at hp
  exact siteBins_injective hp

theorem same_external_ae (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) {f : Ω → Space d}
    (hf : MeasurePreserving f μ (common d))
    (he : ∀ᵐ t ∂μ, ReadsHeat (S.points (f t)) P t) :
    ∀ᵐ t ∂μ, ∀ R x, S.cube R (f t).1 x = P R t x := by
  have hg : ∀ᵐ t ∂μ, S.Good (f t) :=
    ae_of_ae_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact S.good_ae hd hJ hb)
  filter_upwards [hg,he] with t h₁ h₂
  exact S.same_external h₁ h₂

theorem coupled_points (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (T : Schedule d J h β)
    {f g : Ω → Space d} (hf : MeasurePreserving f μ (common d)) (hg : MeasurePreserving g μ (common d))
    (he : ∀ᵐ t ∂μ, S.points (f t) = T.points (g t)) :
    ∀ᵐ t ∂μ, ∀ x c z, S.latticeSpin (f t).1 x c z = T.latticeSpin (g t).1 x c z :=
  S.same_points_ae
    (ae_of_ae_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact S.good_ae hd hJ hb))
    (ae_of_ae_map hg.measurable.aemeasurable (by rw [hg.map_eq]; exact T.good_ae hd hJ hb)) he

end Schedule

end ClockGrid
end
end IsingStability.Stopped


