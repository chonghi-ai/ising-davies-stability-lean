import ClockTripleChain

/-! # The complete finite-dimensional law is consistent under temporal refinement -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


namespace ClockPast
variable {d : ℕ} {J h β : ℝ}

def initial (d : ℕ) (J h β : ℝ) (t : Span) : ClockPast d J h β :=
  (clockCentreValue_compatible d J h β t.val t.property).choose_spec.past

def eraseInitial (hd : 0 < d) (J h β : ℝ) (t u : Span) :
    Factor ((initial d J h β t).advance u) (initial d J h β (joinSpan t u)) where
  read := fun _ => clockMerged _
  ends := fun _ _ => rfl
  square := fun _ _ hRS => clockMerged_clip _ (clockInclude d hRS)
  push R := by
    let q := (clockCentreValue_compatible d J h β t.val t.property).choose
    have hq : CompatibleCubes d J h β t.val (clockCentreValue d J h β t.val) q :=
      (clockCentreValue_compatible d J h β t.val t.property).choose_spec
    let a : CubePairLaws d J h β := (hq.past.exists_step u.property).choose
    have ha : CompatiblePairs d J h β u.val q a := (hq.past.exists_step u.property).choose_spec
    obtain ⟨_,hg⟩ := ha.merged hq u.property
    have hm := (clockCentreValue_compatible d J h β _ (joinSpan t u).property).choose_spec
    have he := (compatible_clock_joint_unique hd (joinSpan t u).property hg hm).2
    exact congrArg (fun g : CubeLaws d J h β => clockJointMass _ (g R)) he

/-- An explicit list of operations merging adjacent intervals of a nonempty grid. -/
inductive Coarsen : Span → List Span → Span → List Span → Type
  | refl (t l) : Coarsen t l t l
  | front (t u l) : Coarsen t (u :: l) (joinSpan t u) l
  | later (t l u v r) : Coarsen t (l ++ u :: v :: r) t (l ++ joinSpan u v :: r)
  | trans {t l u m v r} : Coarsen t l u m → Coarsen u m v r → Coarsen t l v r

/-- Erasing any finite sequence of cuts preserves final spins, commutes with
spatial clipping, and pushes the full law forward to that of the coarser grid. -/
def Coarsen.factor {t u : Span} {l r : List Span} (p : Coarsen t l u r)
    (hd : 0 < d) (J h β : ℝ) :
    Factor ((initial d J h β t).chain l) ((initial d J h β u).chain r) := by
  induction p with
  | refl t l => exact identity _
  | front t u l => exact (eraseInitial hd J h β t u).chain hd l
  | later t l u v r => exact (initial d J h β t).eraseAt hd l u v r
  | trans _ _ ih ij => exact ih.comp ij

theorem Coarsen.pushforward {t u : Span} {l r : List Span} (p : Coarsen t l u r)
    (hd : 0 < d) (J h β : ℝ) (R : ℕ) :
    pushMass ((p.factor hd J h β).read R) (((initial d J h β t).chain l).mass R) =
      ((initial d J h β u).chain r).mass R :=
  (p.factor hd J h β).push R

end ClockPast

end
end IsingStability.Stopped


