import ClockTripleCut

/-! # Finite lists of durations and erasing cuts inside arbitrary histories -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


namespace ClockPast
variable {d : ℕ} {J h β : ℝ} {H G : ClockPast d J h β}

abbrev Span := {r : ℝ // 0 ≤ r}
def joinSpan (u v : Span) : Span := ⟨u.val + v.val,add_nonneg u.property v.property⟩

def advance (H : ClockPast d J h β) (u : Span) : ClockPast d J h β :=
  H.extend (H.exists_step u.property).choose_spec

theorem advance_fst (H : ClockPast d J h β) (u : Span) (R : ℕ) :
    pushMass (Prod.fst : H.Next R → H.Atom R) ((H.advance u).mass R) = H.mass R := by
  have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
  exact ((H.exists_step u.property).choose_spec.1 R).first
    (clockRecordWeight_one _ _ (clockBins_bounds d J h β) (heatThresholds_one _) u.property)

def chain (H : ClockPast d J h β) : List Span → ClockPast d J h β
  | [] => H
  | u :: l => (H.advance u).chain l

def identity (H : ClockPast d J h β) : Factor H H where
  read := fun _ => id
  ends := fun _ _ => rfl
  square := fun _ _ _ => rfl
  push := fun _ => pushMass_id _

def Factor.chain (F : Factor H G) (hd : 0 < d) (l : List Span) :
    Factor (H.chain l) (G.chain l) := by
  induction l generalizing H G with
  | nil => exact F
  | cons u l ih =>
    exact ih (H := H.advance u) (G := G.advance u)
      (F.extend hd u.property (H.exists_step u.property).choose_spec
        (G.exists_step u.property).choose_spec)

/-- A cut anywhere after the initial past, retaining all later words and observations. -/
def eraseAt (H : ClockPast d J h β) (hd : 0 < d) (l : List Span) (u v : Span)
    (r : List Span) :
    Factor (H.chain (l ++ u :: v :: r)) (H.chain (l ++ joinSpan u v :: r)) := by
  induction l generalizing H with
  | nil =>
    have F : Factor ((H.advance u).advance v) (H.advance (joinSpan u v)) :=
      H.dropFactor hd u.property v.property (H.exists_step u.property).choose_spec
        ((H.advance u).exists_step v.property).choose_spec
        (H.exists_step (joinSpan u v).property).choose_spec
    exact F.chain hd r
  | cons w l ih => exact ih (H.advance w)

end ClockPast

end
end IsingStability.Stopped


