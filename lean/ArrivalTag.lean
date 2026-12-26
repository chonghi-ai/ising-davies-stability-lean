import EventPoisson

/-! # Characterization and uniqueness of all local ring labels -/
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

variable {s : Finset ℝ}
abbrev Tag (d : ℕ) (s : Finset ℝ) := RingKey d × ↥s × Mark
variable (F : RingKey d → ↥s → Mark)

theorem tag_site {z : SiteOffsets d R} {w : ClockRecord (ClockCube d R) s}
    {x : ClockCube d R} {k : RingKey d} {m : ↥s} {v : Mark}
    (hp : (x,k,m,v) ∈ realWord F z w) :
    k.1 = latticeSite x ∧ z x ≤ k.2 ∧ k.2 < z x + clockProfile w.2.1 x ∧ v = F k m := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  simp only [Prod.mk.injEq] at hi
  rcases hi with ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,Nat.le_add_right _ _,Nat.add_lt_add_left (prevRings_bound _ _) _,rfl⟩

theorem tag_exists (z : SiteOffsets d R) (w : ClockRecord (ClockCube d R) s)
    (x : ClockCube d R) (n : ℕ) (hl : z x ≤ n) (hu : n < z x + clockProfile w.2.1 x) :
    ∃ m, (x,(latticeSite x,n),m,F (latticeSite x,n) m) ∈ realWord F z w := by
  revert hu
  refine clockRecord_induction s (fun a => n < z x + clockProfile a.2.1 x →
    ∃ m, (x,(latticeSite x,n),m,F (latticeSite x,n) m) ∈ realWord F z a) ?_ ?_ w
  · rw [clockProfile_empty]
    omega
  intro a ih y m h
  rw [realWord_snoc]
  rw [clockProfile_append] at h
  by_cases hn : n < z x + clockProfile a.2.1 x
  · obtain ⟨u,hu⟩ := ih hn
    exact ⟨u,List.mem_append_left _ hu⟩
  split at h
  · subst y
    have he : n = z x + clockProfile a.2.1 x := by omega
    exact ⟨m, List.mem_append_right _ (by rw [he]; simp)⟩
  omega

theorem tag_unique {z : SiteOffsets d R} {w : ClockRecord (ClockCube d R) s}
    {x y : ClockCube d R} {k : RingKey d} {m m' : ↥s} {v v' : Mark}
    (hp : (x,k,m,v) ∈ realWord F z w) (hq : (y,k,m',v') ∈ realWord F z w) :
    m = m' ∧ v = v' := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq
  simp only [Prod.mk.injEq] at hi hj
  have he := shiftedKey_injective z w.2.1 (hi.2.1.trans hj.2.1.symm)
  subst j
  exact ⟨hi.2.2.1.symm.trans hj.2.2.1,hi.2.2.2.symm.trans hj.2.2.2⟩

theorem retained_tag {hr : R ≤ U} {w : TrueWord d U s} {x : ClockCube d R} {k : Tag d s}
    (hp : (x,k) ∈ retainWord hr w) : ∃ y, (y,k) ∈ w := by
  obtain ⟨⟨y,j⟩,hy,hj⟩ := List.mem_filterMap.mp hp
  unfold retainEntry at hj
  obtain ⟨u,_,he⟩ := Option.map_eq_some_iff.mp hj
  exact ⟨y, (show j = k from congrArg Prod.snd he) ▸ hy⟩

end ClockGrid
end
end IsingStability.Stopped

