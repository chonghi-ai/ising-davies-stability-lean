import Heat26Atom

/-! # From the physical threshold rule to the finite transcript at a single ring -/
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

theorem Good.physical_step (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (hab : a ≤ b) (i : ClockCube d R) (m : ↥(clockBins d J h β))
    (he : S.rings R a b ω.1 = clockAppend _ (clockEmpty _) i m)
    (j : ClockCube d R) (hj : torusDepth (clockCentre d R) j < R+1) (c : Bool) :
    X b c (latticeSite j) =
      heatRing (torusProb J h β) (some i) (Midpoint.mark (clockBins d J h β) m.val)
        (X a c ∘ latticeSite) j := by
  obtain ⟨τ,hτ,u,hu,hbin,hs⟩ := hg.singleton hab i m he
  rw [← hbin]
  erw [← ring_eq (clockBins d J h β) (heatThresholds_one _) _ (clockBins_mem J h β) i u]
  by_cases hij : j = i
  · subst j
    have hb : X b c (latticeSite i) = X τ c (latticeSite i) := by
      refine hx.hold hτ.2 _ (fun z hz v => ?_) c
      by_contra hv
      exact hz.1.ne' (hs z ⟨hτ.1.trans hz.1,hz.2⟩ i v hv).1
    obtain ⟨r,hr,hu'⟩ := hx.update (τ,latticeSite i,u) hu
    let y := max a r
    have hay : a ≤ y := le_max_left _ _
    have hyt : y < τ := max_lt hτ.1 hr
    have hxy (k : ClockCube d R) : X y c (latticeSite k) = X a c (latticeSite k) := by
      refine hx.hold hay _ (fun z hz v => ?_) c
      by_contra hv
      exact (hz.2.trans_lt hyt).ne (hs z ⟨hz.1,hz.2.trans (hyt.le.trans hτ.2)⟩ k v hv).1
    have hxa : (X y c ∘ latticeSite : Spin (ClockCube d R)) = X a c ∘ latticeSite :=
      funext hxy
    have ht : X τ c (latticeSite i) = decide (u.val ≤ latticeProb J h β (latticeSite i) (X y c)) :=
      hu' y (le_max_right _ _) hyt c
    rw [hb,ht,latticeProb_site _ _ _ _ hj,hxa,heatRing,Function.update_self]
  · rw [heatRing,Function.update_of_ne hij]
    refine hx.hold hab _ (fun z hz v => ?_) c
    by_contra hv
    exact hij (hs z hz j v hv).2

end Schedule

end ClockGrid
end
end IsingStability.Stopped
