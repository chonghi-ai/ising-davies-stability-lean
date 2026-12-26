import Heat26Unique

/-! # Order, disagreement identity and local regularity for every physical solution -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

open UniformMark
namespace Schedule
variable {S : Schedule d J h β} {ω : Space d} {a b : Span} {X : Span → Bool → Spin (Fin d → ℤ)}

theorem Good.harris_order (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : Span) : X t false ≤ X t true := by
  rw [hg.harris_iff.mp hx]
  intro z
  unfold latticeSpin
  rw [← hg.solution]
  let W : Prefixes Seed d J h β := fun R t x => (S.cube R t x).1
  let n := layer W (innerRadius z) ω.1 t
  let U := innerRadius z + n
  exact heatRun_order (torusProb J h β) (clockBins d J h β) (torusProb_mono J h β hJ hb)
    (clockEncode _ (S.cube U ω.1 t).1.2) (clockInclude d (Nat.le_add_right _ n) (innerSite z))

theorem Good.harris_indicator (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (hJ : 0 ≤ J) (hb : 0 ≤ β) (t : Span) (z : Fin d → ℤ) :
    (if X t true z ≠ X t false z then (1:ℝ) else 0) =
      (spinSign (X t true z) - spinSign (X t false z)) / 2 :=
  ordered_spin_indicator (hg.harris_order hx hJ hb t) z

theorem Good.harris_sides (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (R : ℕ) (t : Span) :
    (∃ r, t.val < r ∧ ∀ y : Span, t.val ≤ y.val → y.val < r → ∀ c (i : ClockCube d R),
      X y c (latticeSite i) = X t c (latticeSite i)) ∧
    (0 < t.val → ∃ l : ℝ, 0 ≤ l ∧ l < t.val ∧ ∀ y y' : Span,
      l < y.val → y.val < t.val → l < y'.val → y'.val < t.val → ∀ c (i : ClockCube d R),
      X y c (latticeSite i) = X y' c (latticeSite i)) := by
  rw [hg.harris_iff.mp hx]
  obtain ⟨r,hr,he⟩ := S.cube_right R ω.1 t
  refine ⟨⟨r,hr,?_⟩,?_⟩
  · intro y h₀ h₁ c i
    rw [S.latticeSpin_site,S.latticeSpin_site,he y h₀ h₁]
  intro ht
  obtain ⟨w,l,hl,hl',hf⟩ := S.cube_left R ω.1 t ht
  refine ⟨l,hl,hl',?_⟩
  intro y y' hy hu hy' hu' c i
  rw [S.latticeSpin_site,S.latticeSpin_site,hf y hy hu,hf y' hy' hu']

end Schedule

end ClockGrid
end
end IsingStability.Stopped
