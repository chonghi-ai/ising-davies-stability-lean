import ArrivalGrowth
import Cone25World

/-! # Site hitting times of the common real-time prefixes -/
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

def localN (t : Seed) (z : Fin d → ℤ) (x : Span) :=
  S.offset (innerRadius z) t x (innerSite z)

theorem localN_site (t : Seed) (z : ClockCube d R) (x : Span) :
    S.localN t (latticeSite z) x = S.offset R t x z :=
  le_antisymm (S.offset_le t le_rfl _ _ (innerSite_lattice _))
    (S.offset_le t le_rfl _ _ (innerSite_lattice _).symm)

theorem localN_mono (t : Seed) (z : Fin d → ℤ) : Monotone (S.localN t z) :=
  fun _ _ h => S.offset_le t h _ _ rfl

def reached (k : RingKey d) (t : Seed) :=
  {x : ℝ | ∃ y : Span, y.val = x ∧ k.2 < S.localN t k.1 y}

theorem reached_bdd (k : RingKey d) (t : Seed) : 0 ∈ lowerBounds (S.reached k t) := by
  rintro _ ⟨y,rfl,_⟩
  exact y.property

def arrival (k : RingKey d) (t : Seed) : Span :=
  ⟨sInf (S.reached k t), by
    rcases (S.reached k t).eq_empty_or_nonempty with he|he
    · rw [he,Real.sInf_empty]
    exact le_csInf he (fun _ h => S.reached_bdd k t h)⟩

theorem reached_nonempty {t : Seed} (ht : S.Recurrent t) (k : RingKey d) :
    (S.reached k t).Nonempty := by
  obtain ⟨i,hi⟩ := ht _ (innerSite k.1) k.2
  exact ⟨_,horizon i,rfl,hi⟩

theorem arrival_le {k : RingKey d} {t : Seed} (he : (S.reached k t).Nonempty) (x : Span) :
    S.arrival k t ≤ x ↔ k.2 < S.localN t k.1 x := by
  constructor
  · intro h
    obtain ⟨r,hr,hw⟩ := S.cube_right (innerRadius k.1) t x
    obtain ⟨_,⟨y,rfl,hy⟩,hyr⟩ := exists_lt_of_csInf_lt he
      (show sInf (S.reached k t) < r from lt_of_le_of_lt h hr)
    rcases le_total y x with hxy|hxy
    · exact hy.trans_le (S.localN_mono t k.1 hxy)
    unfold localN offset at hy
    rw [hw y hxy hyr] at hy
    exact hy
  · exact fun hx => csInf_le ⟨0,S.reached_bdd k t⟩ ⟨x,rfl,hx⟩

theorem arrival_spec {t : Seed} (ht : S.Recurrent t) (z : ClockCube d R) (n : ℕ) (x : Span) :
    S.arrival (latticeSite z,n) t ≤ x ↔ n < S.offset R t x z := by
  rw [S.arrival_le (S.reached_nonempty ht _) x]
  simp only [localN_site]

theorem arrival_pos {t : Seed} (ht : S.Recurrent t) (ho : S.Ordinary t) (k : RingKey d) :
    origin < S.arrival k t := by
  rw [lt_iff_not_ge,S.arrival_le (S.reached_nonempty ht _) origin]
  unfold localN offset
  rw [(ho _).1,clockProfile_empty]
  exact Nat.not_lt_zero _

theorem localN_event (hd : 0 < d) (k : RingKey d) (x : Span) :
    MeasurableSet {t | k.2 < S.localN t k.1 x} :=
  (measurable_const (a := x) |>.prodMk measurable_id)
    (S.cube_joint_event hd (innerRadius k.1)
      (fun w => k.2 < clockProfile w.1.2.1 (innerSite k.1)))

theorem arrival_measurable (hd : 0 < d) (k : RingKey d) : Measurable (S.arrival k) := by
  have hn : MeasurableSet {t | (S.reached k t).Nonempty} := by
    have eq : {t | (S.reached k t).Nonempty} =
        ⋃ i, {t | k.2 < S.localN t k.1 (horizon i)} := by
      ext t
      constructor
      · rintro ⟨_,y,rfl,h⟩
        obtain ⟨i,hi⟩ := exists_nat_gt y.val
        exact Set.mem_iUnion.mpr ⟨i,h.trans_le (S.localN_mono t k.1
          (show y ≤ horizon i from hi.le))⟩
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact ⟨_,horizon i,rfl,hi⟩
    rw [eq]
    exact MeasurableSet.iUnion fun _ => S.localN_event hd k _
  let _ : OrderTopology Span := inferInstanceAs (OrderTopology (Set.Ici (0:ℝ)))
  apply measurable_of_Iic
  intro x
  have eq : S.arrival k ⁻¹' Set.Iic x =
      {t | (S.reached k t).Nonempty}ᶜ ∪ {t | k.2 < S.localN t k.1 x} := by
    ext t
    change S.arrival k t ≤ x ↔ ¬(S.reached k t).Nonempty ∨ _
    by_cases ht : (S.reached k t).Nonempty
    · simpa [ht] using S.arrival_le ht x
    simp only [ht,not_false_eq_true,true_or,iff_true]
    change sInf (S.reached k t) ≤ x.val
    rw [Set.not_nonempty_iff_eq_empty.mp ht,Real.sInf_empty]
    exact x.property
  rw [eq]
  exact hn.compl.union (S.localN_event hd k x)

end Schedule

end ClockGrid
end
end IsingStability.Stopped



