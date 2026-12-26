import ArrivalStream
import Cone25Joint

/-! # On one conull set the marked point measure determines both spin paths -/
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

def Good (ω : Space d) :=
  S.Recurrent ω.1 ∧ S.Ordinary ω.1 ∧ FiniteCones S.cube ω.1 ∧ ∀ R x, Clean (S.cube R ω.1 x).1

theorem good_ae (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) : ∀ᵐ ω ∂common d, S.Good ω := by
  filter_upwards [S.cone_support hd hJ hb,common_ae (S.ordinary_ae hd hJ hb),
    common_ae (S.recurrent_ae hd)] with ω h ho hr
  exact ⟨hr,ho,h.1,h.2.2⟩

def siteBins (w : Record d J h β R) :=
  List.ofFn fun i => (latticeSite (w.2.1 i), w.2.2 i)

theorem siteBins_injective : Function.Injective (siteBins (d:=d) (R:=R) (J:=J) (h:=h) (β:=β)) := by
  rintro ⟨m,u,v⟩ ⟨n,y,z⟩ he
  have eq : m = n := by simpa [siteBins] using congrArg List.length he
  subst n
  have hw : ∀ i, (latticeSite (u i),v i) = (latticeSite (y i),z i) :=
    fun i => congrFun (List.ofFn_injective he) i
  have h₁ : u = y := funext fun i => latticeSite_injective (congrArg Prod.fst (hw i))
  have h₂ : v = z := funext fun i => congrArg Prod.snd (hw i)
  rw [h₁,h₂]

def discretize (J h β : ℝ) (p : Point d) :=
  (p.2.1,bin (clockBins d J h β) (heatThresholds_one _) p.2.2)

theorem decode_stream {ω : Space d} (hg : S.Good ω) (R : ℕ) (x : Span) :
    (S.stream ω R origin x).map (discretize J h β) = siteBins (S.cube R ω.1 x).1 := by
  rw [stream,S.prefix_eq hg.2.1,realWord,List.map_ofFn,List.map_ofFn,siteBins]
  apply congrArg List.ofFn
  funext i
  exact Prod.ext rfl (redraw_bin _ (heatThresholds_one _) (clockBins_bounds d J h β)
    _ _ (hg.2.2.2 R x i))

theorem same_points {T : Schedule d J h β} {ω η : Space d}
    (hg : S.Good ω) (hj : T.Good η) (he : S.points ω = T.points η) :
    (∀ R a b, a ≤ b → S.stream ω R a b = T.stream η R a b) ∧
    (∀ R x, S.cube R ω.1 x = T.cube R η.1 x) ∧
    ∀ x c z, S.latticeSpin ω.1 x c z = T.latticeSpin η.1 x c z := by
  have h₁ : ∀ R a b, a ≤ b → S.stream ω R a b = T.stream η R a b := by
    intro R a b hab
    rw [← T.stream_unique hj.1 hj.2.1 R hab,← he,S.stream_unique hg.1 hg.2.1 R hab]
  have h₂ := hg.2.2.1.same_clock hj.2.2.1.1 (by
    intro R x
    apply siteBins_injective
    rw [← S.decode_stream hg,← T.decode_stream hj,h₁ R origin x x.property])
  exact ⟨h₁,h₂,fun x c z => by rw [latticeSpin,latticeSpin,h₂]⟩

theorem same_points_ae {T : Schedule d J h β} {f g : Ω → Space d}
    (hs : ∀ᵐ t ∂μ, S.Good (f t)) (ht : ∀ᵐ t ∂μ, T.Good (g t))
    (he : ∀ᵐ t ∂μ, S.points (f t) = T.points (g t)) :
    ∀ᵐ t ∂μ, ∀ x c z, S.latticeSpin (f t).1 x c z = T.latticeSpin (g t).1 x c z := by
  filter_upwards [hs,ht,he] with t hx hy hxy
  exact (S.same_points hx hy hxy).2.2

end Schedule

end ClockGrid
end
end IsingStability.Stopped

