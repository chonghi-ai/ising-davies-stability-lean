import ArrivalSegment

/-! # Reconstruction in chronological order and simplicity on the entire lattice -/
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

abbrev Entry (d R : ℕ) (J h β : ℝ) := ClockCube d R × Tag d (clockBins d J h β)
variable {ω : Space d} {a b : Span}

theorem size_step (ht : S.Ordinary ω.1) (R : ℕ) (hab : a ≤ b) {n : ℕ}
    (hl : (S.timedWord ω R a b).length = n+1) :
    ∃ c, a ≤ c ∧ c < b ∧ (S.timedWord ω R a c).length = n ∧
      (S.timedWord ω R c b).length = 1 := by
  rw [S.timedWord_length] at hl
  have ha := S.size_add R ω.1 hab
  have hx : ∃ c, a ≤ c ∧ S.sizeAt R ω.1 c = S.sizeAt R ω.1 a + n := by
    by_cases hn : n = 0
    · exact ⟨a,le_rfl,by omega⟩
    obtain ⟨c,hc⟩ := (ht R).2 b (S.sizeAt R ω.1 a + n) (by omega)
    refine ⟨c,le_of_not_gt fun h => ?_,hc⟩
    have := S.size_mono R ω.1 h.le
    omega
  obtain ⟨c,hac,hc⟩ := hx
  have hcb : c < b := lt_of_not_ge fun h => by
    have := S.size_mono R ω.1 h
    omega
  refine ⟨c,hac,hcb,?_⟩
  rw [timedWord_length,timedWord_length]
  have h₁ := S.size_add R ω.1 hac
  have h₂ := S.size_add R ω.1 hcb.le
  omega

theorem chronological (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1) (R : ℕ) (hab : a ≤ b) :
    (S.timedWord ω R a b).Pairwise (fun p q => S.arrival p.2.1 ω.1 < S.arrival q.2.1 ω.1) := by
  generalize hl : (S.timedWord ω R a b).length = n
  induction n generalizing b with
  | zero => rw [List.length_eq_zero_iff.mp hl]; exact .nil
  | succ n ih =>
    obtain ⟨c,hac,hcb,h₁,h₂⟩ := S.size_step ho R hab hl
    have he : S.timedWord ω R a b = S.timedWord ω R a c ++ S.timedWord ω R c b :=
      (S.rawRings_glue _ R hac hcb.le _).symm
    rw [he,List.pairwise_append]
    refine ⟨ih hac h₁,?_,?_⟩
    · obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp h₂
      rw [hy]
      exact List.pairwise_singleton _ _
    · intro p hp q hq
      exact lt_of_le_of_lt (S.timedWord_entry ht hac hp).2.1.2
        (S.timedWord_entry ht hcb.le hq).2.1.1

theorem arrival_injective (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1) :
    Function.Injective (fun k => S.arrival k ω.1) := by
  intro k l he
  let R := max (innerRadius k.1) (innerRadius l.1)
  let x := clockInclude d (le_max_left _ (innerRadius l.1)) (innerSite k.1)
  let y := clockInclude d (le_max_right (innerRadius k.1) _) (innerSite l.1)
  let b := S.arrival l ω.1
  have hb : origin < b := S.arrival_pos ht ho l
  have hk : S.arrival k ω.1 ∈ Set.Ioc origin b := ⟨S.arrival_pos ht ho k,le_of_eq he⟩
  have hl : S.arrival l ω.1 ∈ Set.Ioc origin b := ⟨hb,le_rfl⟩
  have h₁ := S.timedWord_contains ht hb.le
    (show k.1 = latticeSite x by rw [latticeSite_include,innerSite_lattice]) hk
  have h₂ := S.timedWord_contains ht hb.le
    (show l.1 = latticeSite y by rw [latticeSite_include,innerSite_lattice]) hl
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h₁
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h₂
  have hs := List.pairwise_iff_get.mp (S.chronological ht ho R hb.le)
  rcases lt_trichotomy i j with hlt|heq|hgt
  · have hh := hs i j hlt
    rw [hi,hj] at hh
    exact (ne_of_lt hh he).elim
  · subst j
    exact congrArg (fun p : Entry d R J h β => p.2.1) (hi.symm.trans hj)
  · have hh := hs j i hgt
    rw [hi,hj] at hh
    exact (ne_of_lt hh he.symm).elim

end Schedule

end ClockGrid
end
end IsingStability.Stopped


