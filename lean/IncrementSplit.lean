import IncrementLaw

/-! # Factorization for a last half-open interval after an arbitrary finite history -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {I : Type}

def Separated (a b : I → Span) (s : Finset I) : Prop :=
  (s : Set I).PairwiseDisjoint (fun i => Set.Ioc (a i) (b i))

theorem last_before {a b : I → Span} {s : Finset I} (hs : Separated a b s)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (h : a i ≤ a j) (hp : a j < b j) : b i ≤ a j := by
  by_contra! hn
  have ht : a j < min (b i) (b j) := lt_min hn hp
  exact Set.disjoint_left.mp (hs hi hj hne)
    ⟨h.trans_lt ht,min_le_left _ _⟩ ⟨ht,min_le_right _ _⟩

namespace Schedule
variable (S : Schedule d J h β) {a b : I → Span}

set_option maxHeartbeats 500000 in
theorem split_last (hd : 0 < d) (R : ℕ) (E : I → Record d J h β R → Prop)
    (s : Finset I) (j : I) (hp : a j < b j) (hab : ∀ i ∈ s, a i ≤ b i)
    (he : ∀ i ∈ s, b i ≤ a j) :
    seedLaw {t | (∀ i ∈ s, E i (S.rings R (a i) (b i) t)) ∧ E j (S.rings R (a j) (b j) t)} =
      seedLaw {t | ∀ i ∈ s, E i (S.rings R (a i) (b i) t)} *
        seedLaw {t | E j (S.rings R (a j) (b j) t)} := by
  classical
  let x (z : ↥s × Bool) := if z.2 then b z.1 else a z.1
  let F (m : ↥s × Bool → Shot d J h β R) := ∀ i : ↥s, E i (suffix (m (i,false)).1 (m (i,true)).1)
  have hx : ∀ z, x z ≤ a j := by
    rintro ⟨i,z⟩
    cases z
    · exact (hab i i.property).trans (he i i.property)
    exact he i i.property
  have eq : ∀ t, F (fun z => S.cube R t (x z)) =
      (∀ i ∈ s, E i (S.rings R (a i) (b i) t)) := by
    intro t
    exact propext ⟨fun hh i hi => hh ⟨i,hi⟩,fun hh i => hh i i.property⟩
  have hh := S.fresh_event hd R x hp hx F (E j)
  simp_rw [eq] at hh
  exact hh

end Schedule

end ClockGrid
end
end IsingStability.Stopped
