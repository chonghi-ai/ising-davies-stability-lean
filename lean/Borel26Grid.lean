import Borel26Intensity

/-! # Restricting finite-cut sets to one common bounded grid -/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {K I : Type}

namespace Schedule

theorem covering_grid (s : Finset Span) (T : Span) :
    ∃ (N : ℕ) (u : ℕ → Span), Monotone u ∧ u 0 = origin ∧ u N = T ∧
      ∀ t ∈ s, ∃ i, u i = t := by
  classical
  let r := insert T s
  let b (x : ↥r) := x.val
  obtain ⟨N,u,p,q,hu,_,_,_,hp,hq⟩ := markGrid (fun _ => origin) b (fun x => x.val.property)
  let v : ↥r := ⟨T,Finset.mem_insert_self _ _⟩
  refine ⟨q v,u,hu,le_antisymm ((hu (Nat.zero_le (p v))).trans (hp v).le) (u 0).property,
    hq v,?_⟩
  intro t ht
  exact ⟨_,hq ⟨t,Finset.mem_insert_of_mem ht⟩⟩

theorem grid_cover {N : ℕ} {u : ℕ → Span} (h₀ : u 0 = origin) {t : Span}
    (ht : t ∈ Set.Ioc origin (u N)) :
    ∃ i : Fin N, t ∈ Set.Ioc (u i) (u (i.val+1)) := by
  classical
  have ex : ∃ n, t ≤ u n := ⟨N,ht.2⟩
  have hn : Nat.find ex ≤ N := Nat.find_min' ex ht.2
  have hz : Nat.find ex ≠ 0 := fun h => ht.1.not_ge (by
    have hs := Nat.find_spec ex
    rwa [h,h₀] at hs)
  refine ⟨⟨Nat.find ex - 1,by omega⟩,lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex from Nat.sub_lt (Nat.pos_of_ne_zero hz) (by decide))),?_⟩
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] using Nat.find_spec ex

theorem common_cut {s : Finset Span} {u : ℕ → Span} (hu : Monotone u)
    (hs : ∀ t ∈ s, ∃ i, u i = t) {n : ℕ} {t : Span}
    (ht : t ∈ Set.Ioc (u n) (u (n+1))) :
    ∀ r ∈ s, t ≤ r ↔ u (n+1) ≤ r := by
  intro r hr
  obtain ⟨i,rfl⟩ := hs r hr
  exact ⟨fun h => hu (show n+1 ≤ i from Nat.lt_of_not_ge fun hi =>
    ht.1.not_ge (h.trans (hu hi))),fun h => ht.2.trans h⟩

def onGrid {N : ℕ} (R : ℕ) (u : ℕ → Span) (B : K → Set (Point d)) (i : Fin N)
    (k : K) (x : ClockCube d R) : Set Mark := {v | (u (i.val+1),latticeSite x,v) ∈ B k}

theorem onGrid_meas {N : ℕ} (R : ℕ) (u : ℕ → Span) {B : K → Set (Point d)}
    (hm : ∀ k, MeasurableSet (B k)) (i : Fin N) (k : K) (x : ClockCube d R) :
    MeasurableSet (onGrid R u B i k x) :=
  (measurable_const.prodMk (measurable_const.prodMk measurable_id)) (hm k)

theorem onGrid_disjoint {N : ℕ} (R : ℕ) (u : ℕ → Span) {B : K → Set (Point d)}
    (hj : Pairwise (Function.onFun Disjoint B)) (i : Fin N) (x : ClockCube d R) :
    Pairwise (Function.onFun Disjoint (fun k => onGrid R u B i k x)) := by
  intro k l hkl
  exact Set.disjoint_left.mpr fun v hv hw =>
    Set.disjoint_left.mp (hj hkl) (show (u (i.val+1),latticeSite x,v) ∈ B k from hv) hw

theorem grid_strips {N : ℕ} {u : ℕ → Span} (hu : Monotone u) (h₀ : u 0 = origin)
    {s : Finset Span} (hs : ∀ t ∈ s, ∃ i, u i = t) {B : K → Set (Point d)}
    (hb : ∀ t v : Span, (∀ r ∈ s, t ≤ r ↔ v ≤ r) →
      ∀ y k, (t,y) ∈ B k ↔ (v,y) ∈ B k) (k : K) :
    cellBox d R (u N) ∩ B k = strips (fun i : Fin N => u i)
      (fun i => u (i.val+1)) (onGrid R u B) k := by
  ext p
  rw [strips,Set.mem_iUnion]
  constructor
  · rintro ⟨⟨ht,x,hx,_⟩,hp⟩
    obtain ⟨i,hi⟩ := grid_cover h₀ ht
    refine ⟨i,hi,x,hx,?_⟩
    have h := (hb _ _ (common_cut hu hs hi) p.2 k).mp hp
    change (u (i.val+1),latticeSite x,p.2.2) ∈ B k
    rw [← hx]
    exact h
  rintro ⟨i,hi,x,hx,hv⟩
  have h : origin ≤ u i := (u i).property
  refine ⟨⟨⟨h.trans_lt hi.1,hi.2.trans (hu i.isLt)⟩,x,hx,Set.mem_univ _⟩,
    (hb _ _ (common_cut hu hs hi) p.2 k).mpr ?_⟩
  change (u (i.val+1),p.2.1,p.2.2) ∈ B k
  rw [hx]
  exact hv

end Schedule
end ClockGrid
end
end IsingStability.Stopped
