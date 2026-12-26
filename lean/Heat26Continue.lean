import Heat26Step

/-! # An external physical solution induces every finite interval transcript -/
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

theorem Good.continuation (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (R : ℕ) (hab : a ≤ b) :
    clockContinue (clockBins d J h β) (torusProb J h β) (torusDepth (clockCentre d R)) (R+1)
      (fun c => X a c ∘ latticeSite) (S.rings R a b ω.1) (fun c => X b c ∘ latticeSite) := by
  generalize hl : (S.timedWord ω R a b).length = n
  induction n generalizing b with
  | zero =>
    have he : S.rings R a b ω.1 = clockEmpty _ := by
      have hw := (S.timedWord_length ω R a b).symm.trans hl
      generalize S.rings R a b ω.1 = w at hw ⊢
      rcases w with ⟨n,u⟩
      change n = 0 at hw
      subst n
      exact congrArg (Sigma.mk (β := fun k => (Fin k → ClockCube d R) ×
        (Fin k → ↥(clockBins d J h β))) 0) (Subsingleton.elim _ _)
    rw [he]
    exact ⟨_,fun i _ c => hg.empty hx hab hl i c,rfl⟩
  | succ n ih =>
    obtain ⟨s,has,hsb,h₁,h₂⟩ := S.size_step hg.2.1 R hab hl
    rw [timedWord_length] at h₂
    obtain ⟨i,m,he⟩ := singleton_form _ h₂
    rw [← S.rings_glue R has hsb.le,he,clockConcat_append,clockConcat_empty,clockContinue_append]
    exact ⟨_,ih has h₁,hg.physical_step hx hsb.le i m he⟩

def externalShots (S : Schedule d J h β) (X : Span → Bool → Spin (Fin d → ℤ)) :
    Paths Seed d J h β :=
  fun R t x => ⟨(S.cube R t x).1,fun c => X x c ∘ latticeSite⟩

theorem Good.coherent (hg : S.Good ω) (hx : Harris J h β (S.points ω) X) :
    CoherentPath (S.externalShots X) ω.1 := by
  refine ⟨hg.2.2.1.1.start,?_,?_,?_⟩
  · intro R x
    have h0 : followsHeat (S.externalShots X R ω.1 origin) := by
      unfold followsHeat externalShots
      dsimp only
      rw [hg.2.2.1.1.start]
      exact fun i _ c => hx.start c (latticeSite i)
    have hw := clockContinue_join _ _ _ _ (S.cube R ω.1 origin).1 _ _ _ h0
      (hg.continuation hx R (show origin ≤ x from x.property))
    rw [S.rings_prefix R (show origin ≤ x from x.property)] at hw
    exact hw
  · intro R U hr x
    refine Sigma.ext (hg.prefixes.clip hr x) (heq_of_eq ?_)
    funext c i
    exact congrArg (X x c) (latticeSite_include hr i).symm
  intro R x y hxy
  exact ⟨_,S.rings_prefix R hxy _,hg.continuation hx R hxy⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped
