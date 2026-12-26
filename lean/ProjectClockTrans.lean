import ProjectClockCube

/-! # The record and terminal-law restrictions compose exactly -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {A B C : Type}

theorem pushMass_indicator (f : A → B) (u : A → ℝ) (hu : Summable u) (b : B) :
    HasSum (fun a => u a * (if f a = b then 1 else 0)) (pushMass f u b) := by
  have h := (hasSum_subtype_iff_indicator (s := {a | f a = b})).mp
    (hu.subtype (fun a => f a = b)).hasSum
  refine h.congr_fun fun a => ?_
  simp [Set.indicator]

theorem pushMass_trans (f : A → B) (g : B → C) (u : A → ℝ) (hu : Summable u) :
    pushMass g (pushMass f u) = pushMass (g ∘ f) u := by
  have hs : Summable (pushMass f u) := by
    simpa using (pushMass_test f u hu (fun _ => 1) (by simpa using hu.hasSum)).summable
  funext c
  exact (pushMass_indicator g _ hs c).unique (pushMass_test f u hu
    (fun b => if g b = c then 1 else 0) (pushMass_indicator (g ∘ f) u hu c))

theorem pushMass_id (u : A → ℝ) : pushMass id u = u := by
  funext a
  exact tsum_eq_single (f := fun x : {x // id x = a} => u x.val)
    ⟨a,rfl⟩ (fun x hx => (hx (Subtype.ext x.property)).elim)

variable (s : Finset ℝ)

theorem clockRecord_induction (P : ClockRecord A s → Prop) (hz : P (clockEmpty s))
    (ha : ∀ a, P a → ∀ i m, P (clockAppend s a i m)) : ∀ a, P a := by
  rintro ⟨n,u,m⟩
  induction n with
  | zero =>
    rw [show u = Fin.elim0 from Subsingleton.elim _ _,show m = Fin.elim0 from Subsingleton.elim _ _]
    exact hz
  | succ n ih =>
    obtain ⟨⟨i,u⟩,rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => A)).surjective u
    obtain ⟨⟨v,m⟩,rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => ↥s)).surjective m
    exact ha ⟨n,u,m⟩ (ih u m) i v

theorem clockClip_id : clockClip s (Function.Embedding.refl A) = id := by
  funext a
  refine clockRecord_induction s (fun b => clockClip s (Function.Embedding.refl A) b = b)
    rfl ?_ a
  intro b hb i m
  have hi : clockSite (Function.Embedding.refl A) (some i) = some i := clockSite_hit _ _
  rw [clockClip_append,hi,hb]
  rfl

theorem clockClip_trans (e : A ↪ B) (f : B ↪ C) :
    clockClip s e ∘ clockClip s f = clockClip s (e.trans f) := by
  funext a
  refine clockRecord_induction s (fun b =>
    clockClip s e (clockClip s f b) = clockClip s (e.trans f) b) rfl ?_ a
  intro b hb i m
  have hi : clockSite e (clockSite f (some i)) = clockSite (e.trans f) (some i) := by
    apply Option.ext
    intro j
    rw [clockSite_iff,clockSite_iff,clockSite_iff]
    rfl
  rw [clockClip_append,clockClip_append,← hi,← hb]
  cases clockSite f (some i) with
  | none => rfl
  | some j => exact clockClip_append s e _ j m

theorem clipAtom_trans (e : A ↪ B) (f : B ↪ C) :
    clipAtom s e ∘ clipAtom s f = clipAtom s (e.trans f) := by
  funext z
  simp only [Function.comp_apply,clipAtom,← clockClip_trans]
  rfl

theorem projectJoint_id (Q : ClockJoint A s) :
    projectJoint s (Function.Embedding.refl A) Q = Q := by
  have he : clipAtom s (Function.Embedding.refl A) = id := by
    funext z
    rw [clipAtom,clockClip_id]
    rfl
  funext n u m U
  rw [projectJoint,he,pushMass_id]
  rfl

theorem projectJoint_trans (e : A ↪ B) (f : B ↪ C) (Q : ClockJoint C s)
    (hu : Summable (clockJointMass s Q)) :
    projectJoint s e (projectJoint s f Q) = projectJoint s (e.trans f) Q := by
  funext n u m U
  change pushMass (clipAtom s e) (pushMass (clipAtom s f) (clockJointMass s Q)) ⟨⟨n,u,m⟩,U⟩ = _
  rw [pushMass_trans _ _ _ hu,clipAtom_trans]
  rfl

end
end IsingStability.Stopped

