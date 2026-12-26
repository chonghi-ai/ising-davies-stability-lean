import ArrivalPoisson
import ArrivalOrder

/-! # Recover ordered observations from the counting measure alone -/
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

def stream (ω : Space d) (R : ℕ) (a b : Span) : List (Point d) :=
  (S.timedWord ω R a b).map fun p => (S.arrival p.2.1 ω.1,latticeSite p.1,p.2.2.2)

theorem point_positive (ω : Space d) (p : Point d) :
    S.points ω {p} ≠ 0 ↔ ∃ k, S.pointAt k ω = p := by
  classical
  rw [points,Measure.sum_apply_of_countable,Ne,tsum_eq_zero_iff]
  simp [Set.indicator]

variable {ω : Space d} {a b : Span}

theorem stream_mem (ht : S.Recurrent ω.1) (R : ℕ) (hab : a ≤ b) (p : Point d) :
    p ∈ S.stream ω R a b ↔ S.points ω {p} ≠ 0 ∧ p.1 ∈ Set.Ioc a b ∧
      ∃ x : ClockCube d R, p.2.1 = latticeSite x := by
  rw [stream,List.mem_map,point_positive]
  constructor
  · rintro ⟨⟨x,k,m,v⟩,hi,rfl⟩
    obtain ⟨hx,h₁,_,hv⟩ := S.timedWord_entry ht hab hi
    exact ⟨⟨k,Prod.ext rfl (Prod.ext hx hv.symm)⟩,h₁,x,rfl⟩
  · rintro ⟨⟨k,rfl⟩,hi,x,hx⟩
    exact ⟨_,S.timedWord_contains ht hab hx hi,Prod.ext rfl (Prod.ext hx.symm rfl)⟩

theorem stream_sorted (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1) (R : ℕ) (hab : a ≤ b) :
    (S.stream ω R a b).Pairwise (fun p q => p.1 < q.1) :=
  List.pairwise_map.mpr (S.chronological ht ho R hab)

def ReadsPoints (M : Measure (Point d)) (R : ℕ) (a b : Span) (l : List (Point d)) : Prop :=
  l.Pairwise (fun p q => p.1 < q.1) ∧
  ∀ p, p ∈ l ↔ M {p} ≠ 0 ∧ p.1 ∈ Set.Ioc a b ∧ ∃ x : ClockCube d R, p.2.1 = latticeSite x

theorem stream_unique (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1) (R : ℕ) (hab : a ≤ b)
    (l : List (Point d)) : ReadsPoints (S.points ω) R a b l ↔ l = S.stream ω R a b := by
  have hs := S.stream_sorted ht ho R hab
  have hm := S.stream_mem ht R hab
  constructor
  · rintro ⟨hl,he⟩
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.not_ge h₂.le).elim) hl hs ?_
    have nod (w : List (Point d)) (hw : w.Pairwise (fun p q => p.1 < q.1)) : w.Nodup :=
      hw.imp fun h => fun eq => h.ne (congrArg Prod.fst eq)
    exact (List.perm_ext_iff_of_nodup (nod _ hl) (nod _ hs)).mpr fun p => (he p).trans (hm p).symm
  · rintro rfl
    exact ⟨hs,hm⟩

theorem prefix_eq (ho : S.Ordinary ω.1) (R : ℕ) (b : Span) :
    S.timedWord ω R origin b =
      realWord (sampler _ (clockBins_bounds d J h β) ω.2) 0 (S.cube R ω.1 b).1 := by
  have he := S.rawRings_prefix (sampler _ (clockBins_bounds d J h β) ω.2) R
    (show origin ≤ b from b.property) ω.1
  simp only [rawCube,(ho R).1,realWord_empty,List.nil_append] at he
  exact he

end Schedule

end ClockGrid
end
end IsingStability.Stopped


