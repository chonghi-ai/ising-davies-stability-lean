import ClockMeasureJoint

/-! # Real marginals, simultaneous restriction and local dynamics -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


namespace Schedule
variable (S : Schedule d J h β)

theorem cube_marginal (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Span) :
    ∃ Q, CompatibleCubes d J h β x.val (uInfinity d J h β x.val) Q ∧
      ∀ R z, MeasurableSet {t | S.cube R t x = z} ∧
        seedLaw {t | S.cube R t x = z} = ENNReal.ofReal (clockJointMass _ (Q R) z) := by
  let w := clockCentreValue_compatible d J h β x.val x.property
  refine ⟨w.choose,?_,fun R z => ?_⟩
  · rw [← clockCentreValue_eq_limit hd _ _ _ hJ hb _ x.property]
    exact w.choose_spec
  change _ ∧ _ = ENNReal.ofReal (joint d J h β x R z)
  rcases x.property.eq_or_lt with hz|hp
  · have he : x = origin := Subtype.ext hz.symm
    subst x
    have hh := S.cube_grid hd R (fun _ : Unit => origin) [] trivial (fun _ => rfl) (fun f => f ()) z
    rw [← show pushMass id (joint d J h β origin R) = _ from pushMass_id _]
    exact hh
  rw [← at_top hd _ _ _ x R]
  exact S.cube_grid hd R (fun _ : Unit => x) [x] ⟨trivial,hp⟩
    (fun _ => Or.inl rfl) (fun f => f ()) z

theorem cube_follows (R : ℕ) (t : Seed) {x y : Span} (hxy : x.val ≤ y.val) :
    Follows (S.cube R t x) (S.cube R t y) := by
  rcases hxy.eq_or_lt with he|hlt
  · rw [show x = y from Subtype.ext he]
    exact Follows.refl _
  obtain ⟨r,h1,e1⟩ := S.cube_germ R t x
  obtain ⟨s,h2,e2⟩ := S.cube_germ R t y
  obtain ⟨q,hq,hq'⟩ := between_times x.property (lt_min h1 hlt)
  obtain ⟨u,hu,hu'⟩ := between_times y.property h2
  rw [← e1 q hq (lt_min_iff.mp hq').1,← e2 u hu hu']
  exact S.follows R t (stamp_mono.mp ((lt_min_iff.mp hq').2.trans hu)).le

theorem cube_variation (R : ℕ) (t : Seed) (T : Span) {n : ℕ} (u : ℕ → Span)
    (hu : ∀ i, i < n → (u i).val ≤ (u (i+1)).val)
    (hm : ∀ i, i < n → S.cube R t (u i) ≠ S.cube R t (u (i+1)))
    (hb : (u n).val ≤ T.val) :
    n ≤ (S.cube (wide d R) t T).1.1 := by
  have he : (S.cube (wide d R) t T).1 = (S.path (wide d R) t T).1 :=
    congrArg Prod.fst (S.cube_active (wide d R) t T)
  rw [he]
  exact S.path_variation _ t T u hu (fun i h he' => hm i h (congrArg (whole (R := R)) he')) hb

end Schedule

end ClockGrid
end
end IsingStability.Stopped
