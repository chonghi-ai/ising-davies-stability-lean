import ClockSuffixExtension

/-! # Forgetting observations commutes with spatial restriction and independent continuation -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


namespace ClockPast
variable {d : ℕ} {J h β u v : ℝ} {H G K : ClockPast d J h β}

/-- A deterministic map of histories preserving terminal spins, projections and laws. -/
structure Factor (H G : ClockPast d J h β) where
  read : ∀ R, H.Atom R → G.Atom R
  ends : ∀ R z, G.terminal R (read R z) = H.terminal R z
  square : ∀ R S hRS, read R ∘ H.clip R S hRS = G.clip R S hRS ∘ read S
  push : ∀ R, pushMass (read R) (H.mass R) = G.mass R

def Factor.comp (F : Factor H G) (E : Factor G K) : Factor H K where
  read := fun R => E.read R ∘ F.read R
  ends := fun R z => (E.ends R (F.read R z)).trans (F.ends R z)
  square R S hRS := by
    rw [Function.comp_assoc,F.square,← Function.comp_assoc,E.square,Function.comp_assoc]
  push R := by rw [← pushMass_trans _ _ _ (H.total R).summable,F.push,E.push]

def Factor.lift (F : Factor H G) (R : ℕ) : H.Next R → G.Next R := Prod.map (F.read R) id

theorem Factor.lift_square (F : Factor H G) (R S : ℕ) (hRS : R ≤ S) :
    F.lift R ∘ H.nextClip R S hRS = G.nextClip R S hRS ∘ F.lift S :=
  funext fun z => Prod.ext (congrFun (F.square R S hRS) z.1) rfl

theorem Factor.transport (F : Factor H G) (hu : 0 ≤ u) {a : H.Laws} (ha : H.Compatible u a) :
    G.Compatible u (fun R => pushMass (F.lift R) (a R)) := by
  constructor
  · intro R
    have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
    have h' := ClockSuffixLaw.mapPast (ha.1 R) (H.nonneg R) (H.total R) (clockBins_bounds d J h β)
      (heatThresholds_one _) hu (F.read R) (G.terminal R) (F.ends R)
    rw [F.push] at h'
    exact h'
  intro R S hRS
  rw [pushMass_trans _ _ _ (ha.1 S).2.1.summable,← F.lift_square,
    ← pushMass_trans _ _ _ (ha.1 S).2.1.summable,ha.2]

def Factor.extend (F : Factor H G) (hd : 0 < d) (hu : 0 ≤ u)
    {a : H.Laws} {b : G.Laws} (ha : H.Compatible u a) (hb : G.Compatible u b) :
    Factor (H.extend ha) (G.extend hb) where
  read := F.lift
  ends := fun _ _ => rfl
  square := F.lift_square
  push := congrFun (G.eq hd hu (F.transport hu ha) hb)

theorem drop_square (H : ClockPast d J h β) {a : H.Laws}
    (ha : H.Compatible u a) (R S : ℕ) (hRS : R ≤ S) :
    clockDropCut (clockBins d J h β) ∘ (H.extend ha).nextClip R S hRS =
    H.nextClip R S hRS ∘ clockDropCut (clockBins d J h β) := by
  funext z
  exact Prod.ext rfl (congrFun (clockMerged_clip _ (clockInclude d hRS)) (z.1.2,z.2))

theorem drop_compatible (H : ClockPast d J h β) (hv : 0 ≤ v)
    {a : H.Laws} (ha : H.Compatible u a) {b : (H.extend ha).Laws}
    (hb : (H.extend ha).Compatible v b) :
    H.Compatible (u+v) (fun R => pushMass (clockDropCut _) (b R)) := by
  constructor
  · intro R
    have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
    exact ClockSuffixLaw.merge (ha.1 R) (hb.1 R)
      (clockBins_bounds d J h β) (heatThresholds_one _) hv
  intro R S hRS
  erw [pushMass_trans (clockDropCut _) (H.nextClip R S hRS) _ (hb.1 S).2.1.summable,
    ← H.drop_square ha,
    ← pushMass_trans _ _ _ (hb.1 S).2.1.summable,hb.2]

def dropFactor (H : ClockPast d J h β) (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {a : H.Laws} (ha : H.Compatible u a) {b : (H.extend ha).Laws}
    (hb : (H.extend ha).Compatible v b) {c : H.Laws} (hc : H.Compatible (u+v) c) :
    Factor ((H.extend ha).extend hb) (H.extend hc) where
  read := fun _ => clockDropCut _
  ends := fun _ _ => rfl
  square := H.drop_square ha
  push := congrFun (H.eq hd (add_nonneg hu hv) (H.drop_compatible hv ha hb) hc)

end ClockPast

end
end IsingStability.Stopped


