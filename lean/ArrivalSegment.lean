import ArrivalCell

/-! # Exact membership in all marked windows via arrival times -/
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

local notation "B" => clockBins d J h β

abbrev timedWord (ω : Space d) (R : ℕ) (a b : Span) : TrueWord d R B :=
  S.rawRings (sampler _ (clockBins_bounds d J h β) ω.2) R a b ω.1

variable {ω : Space d} {x : ClockCube d R} {a b : Span} {k : RingKey d} {m : ↥(clockBins d J h β)} {v : Mark}

theorem timedWord_length (ω : Space d) (R : ℕ) (a b : Span) :
    (S.timedWord ω R a b).length = (S.rings R a b ω.1).1 := by
  simp [timedWord,rawRings,realWord]

theorem timedWord_cell (hab : a ≤ b) (hp : (x,k,m,v) ∈ S.timedWord ω R a b) :
    S.chosenCell k ω.1 = m := by
  apply S.chosenCell_eq
  obtain ⟨n,hn⟩ := exists_nat_gt b.val
  refine ⟨R,n,x,?_⟩
  rw [← S.rawRings_prefix blind R (show b ≤ horizon n from hn.le),
      ← S.rawRings_prefix blind R hab]
  apply List.mem_append_left
  apply List.mem_append_right
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  simp only [Prod.mk.injEq] at hi
  exact List.mem_ofFn.mpr ⟨i,by simp only [hi.1,hi.2.1,hi.2.2.1]⟩

theorem timedWord_entry (ht : S.Recurrent ω.1) (hab : a ≤ b)
    (hp : (x,k,m,v) ∈ S.timedWord ω R a b) :
    k.1 = latticeSite x ∧ S.arrival k ω.1 ∈ Set.Ioc a b ∧
      m = S.chosenCell k ω.1 ∧ v = S.markAt k ω := by
  have hc := S.timedWord_cell hab hp
  obtain ⟨hx,h₁,h₂,he⟩ := tag_site _ hp
  refine ⟨hx,?_,hc.symm,by rw [markAt,hc]; exact he⟩
  have hle (y : Span) : S.arrival k ω.1 ≤ y ↔ k.2 < S.offset R ω.1 y x := by
    rw [S.arrival_le (S.reached_nonempty ht _) y,hx,S.localN_site]
  refine ⟨lt_of_not_ge fun h => (hle a |>.mp h).not_ge h₁, (hle b).mpr ?_⟩
  rw [← S.offset_add R ω.1 hab]
  exact h₂

theorem timedWord_contains (ht : S.Recurrent ω.1) (hab : a ≤ b)
    (hx : k.1 = latticeSite x) (hi : S.arrival k ω.1 ∈ Set.Ioc a b) :
    (x,k,S.chosenCell k ω.1,S.markAt k ω) ∈ S.timedWord ω R a b := by
  have hle (y : Span) : S.arrival k ω.1 ≤ y ↔ k.2 < S.offset R ω.1 y x := by
    rw [S.arrival_le (S.reached_nonempty ht _) y,hx,S.localN_site]
  have h₁ : S.offset R ω.1 a x ≤ k.2 := le_of_not_gt fun h => hi.1.not_ge ((hle a).mpr h)
  have h₂ := (hle b).mp hi.2
  rw [← S.offset_add R ω.1 hab] at h₂
  let F := sampler _ (clockBins_bounds d J h β) ω.2
  obtain ⟨m,hp⟩ := tag_exists F (S.offset R ω.1 a) (S.rings R a b ω.1) x k.2 h₁ h₂
  rw [show (latticeSite x,k.2) = k from Prod.ext hx.symm rfl] at hp
  have hc := S.timedWord_cell (ω := ω) hab hp
  rw [markAt,hc]
  exact hp

theorem timedWord_iff (ht : S.Recurrent ω.1) (hab : a ≤ b) :
    (x,k,m,v) ∈ S.timedWord ω R a b ↔ k.1 = latticeSite x ∧
      S.arrival k ω.1 ∈ Set.Ioc a b ∧ m = S.chosenCell k ω.1 ∧ v = S.markAt k ω := by
  refine ⟨S.timedWord_entry ht hab,?_⟩
  rintro ⟨hx,hi,rfl,rfl⟩
  exact S.timedWord_contains ht hab hx hi

end Schedule

end ClockGrid
end
end IsingStability.Stopped



