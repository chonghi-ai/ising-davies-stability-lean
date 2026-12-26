import RefreshObserve

/-! # The ordered word and actual marks have the product rectangular law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockGrid ClockPast
variable {d R n : ℕ} {J h β : ℝ}

theorem fixed_read_iff (w : Record d J h β R) (v : Tape d)
    (u : Fin n → ClockCube d R) (E : Fin n → Set Mark) :
    (w.1 = n ∧ siteArray w n = u) ∧ markArray w n v ∈ Set.univ.pi E ↔
      ∃ m : Fin n → ↥(clockBins d J h β), w = ⟨n,u,m⟩ ∧
      readMarks (sampler _ (clockBins_bounds d J h β) v) u m ∈ Set.univ.pi E := by
  constructor
  · rintro ⟨⟨he,hu⟩,hv⟩
    subst n
    rw [sites_exact] at hu
    subst u
    rw [marks_exact] at hv
    exact ⟨_,rfl,hv⟩
  · rintro ⟨m,rfl,hm⟩
    refine ⟨⟨rfl,sites_exact _⟩,?_⟩
    have hh : markArray (⟨n,u,m⟩ : Record d J h β R) n v =
        readMarks (sampler _ (clockBins_bounds d J h β) v) u m :=
      marks_exact (⟨n,u,m⟩ : Record d J h β R) v
    rwa [hh]

variable (S : Schedule d J h β) (hd : 0 < d) (R : ℕ) (x : Span)

variable (hJ : 0 ≤ J) (hb : 0 ≤ β)
include hJ hb

theorem observe_box (u : Fin n → ClockCube d R) (E : Fin n → Set Mark)
    (hE : ∀ i, MeasurableSet (E i)) :
    let X := observe S hd R x
    common d (X.word n u ∩ {ω | X.marks n ω ∈ Set.univ.pi E}) =
      ENNReal.ofReal (orderedClockMass (ClockCube d R) x.val n) * ∏ i, unitLaw (E i) := by
  classical
  have ht := x.property
  let X := observe S hd R x
  let B := clockBins d J h β
  let W (m : Fin n → ↥B) := {t | (S.cube R t x).1 = (⟨n,u,m⟩ : Record d J h β R)}
  let H (m : Fin n → ↥B) := {v | readMarks (sampler _ (clockBins_bounds d J h β) v) u m ∈
    Set.univ.pi E}
  let D (m : Fin n → ↥B) := W m ×ˢ H m
  have he : X.word n u ∩ {ω | X.marks n ω ∈ Set.univ.pi E} = ⋃ m, D m := by
    ext ω
    rw [Set.mem_iUnion]
    exact fixed_read_iff (S.cube R ω.1 x).1 ω.2 u E
  have hm (m) : MeasurableSet (D m) := by
    have hw : MeasurableSet (W m) :=
      (measurable_const.prodMk measurable_id)
        (S.cube_joint_event hd R (fun z => z.1 = ⟨n,u,m⟩))
    exact hw.prod ((raw_marks_measurable _ (clockBins_bounds d J h β) u m)
      (MeasurableSet.univ_pi hE))
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro m l hne
    apply Set.disjoint_left.mpr
    intro ω hw hl
    have eq : (⟨n,u,m⟩ : Record d J h β R) = ⟨n,u,l⟩ := Eq.trans (Eq.symm hw.1) hl.1
    exact hne (by simpa using eq)
  change common d (X.word n u ∩ {ω | X.marks n ω ∈ Set.univ.pi E}) = _
  rw [he,measure_iUnion hdis hm,tsum_fintype,← mix_cells B (heatThresholds_one _)
    (clockBins_bounds d J h β) E hE,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hw := record_atom S hd R x hJ hb (⟨n,u,m⟩ : Record d J h β R)
  change common d (W m ×ˢ H m) = _
  rw [common_rectangle,show seedLaw (W m) = _ from hw,
    show noise d (H m) = _ from noise_marked _ (clockBins_bounds d J h β) u m E hE,
    clockRecordWeight,ENNReal.ofReal_mul (by unfold orderedClockMass; positivity),mul_assoc]

theorem observe_word (u : Fin n → ClockCube d R) :
    common d ((observe S hd R x).word n u) =
      ENNReal.ofReal (orderedClockMass (ClockCube d R) x.val n) := by
  simpa using observe_box S hd R x hJ hb u (fun _ => Set.univ) (fun _ => .univ)

theorem observe_order :
    ExchangeableClockLaw x.val
      (fun i u => (common d ((observe S hd R x).word i u)).toReal) := by
  apply (exchangeableClock_iff _ _).mpr
  intro n u
  rw [observe_word S hd R x hJ hb u,ENNReal.toReal_ofReal]
  have ht := x.property
  unfold orderedClockMass
  positivity

end UniformMark
end
end IsingStability.Stopped



