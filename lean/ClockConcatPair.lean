import ClockConcatMiddle
import FixedClockUniqueness

/-! # Two-time laws with a fresh independent increment

An atom consists of two successive marked records and their observed
terminal spin pairs. The first full atom is independent of the second
record. The final spin pair can depend on both records. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


section Mass
variable {A B C D : Type} {u : A → ℝ} {v : B → ℝ}

theorem pushMass_one (f : A → B) (h : HasSum u 1) : HasSum (pushMass f u) 1 := by
  simpa using pushMass_test f u h.summable (fun _ => 1) (by simpa using h)

theorem pushMass_prod (f : A → C) (g : B → D)
    (hu : Summable u) (hv : Summable v) (hu' : 0 ≤ u) (hv' : 0 ≤ v) :
    pushMass (Prod.map f g) (fun a => u a.1 * v a.2) =
      fun z => pushMass f u z.1 * pushMass g v z.2 := by
  funext z
  rcases z with ⟨x,y⟩
  let e : ({a // f a = x} × {b // g b = y}) ≃ {w : A × B // Prod.map f g w = (x,y)} :=
    { toFun := fun z => ⟨(z.1.val,z.2.val),Prod.ext z.1.property z.2.property⟩
      invFun := fun z => (⟨z.val.1,congrArg Prod.fst z.property⟩,
        ⟨z.val.2,congrArg Prod.snd z.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [pushMass,← e.tsum_eq]
  have hf := hu.subtype (fun a => f a = x)
  have hg := hv.subtype (fun b => g b = y)
  exact (hf.hasSum.mul hg.hasSum (hf.mul_of_nonneg hg (fun _ => hu' _) (fun _ => hv' _))).tsum_eq

theorem pushMass_first (u : A → ℝ) (hv : HasSum v 1) :
    pushMass Prod.fst (fun a => u a.1 * v a.2) = u := by
  funext x
  let e : B ≃ {z : A × B // z.1 = x} :=
    { toFun := fun b => ⟨(x,b),rfl⟩
      invFun := fun z => z.val.2
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext z.property.symm rfl) }
  rw [pushMass,← e.tsum_eq]
  exact (hv.mul_left (u x)).tsum_eq.trans (mul_one _)
end Mass

abbrev ClockPair (A : Type) (s : Finset ℝ) := ClockAtom A s × ClockAtom A s
abbrev ClockPairMass (A : Type) (s : Finset ℝ) := ClockPair A s → ℝ

variable {A B : Type} (s : Finset ℝ)
def clockFuture (z : ClockPair A s) : ClockAtom A s × ClockRecord A s := (z.1,z.2.1)
def clockMerged (z : ClockPair A s) : ClockAtom A s :=
  ⟨clockConcat s z.1.1 z.2.1,z.2.2⟩

def clipClockPair (e : A ↪ B) : ClockPair B s → ClockPair A s :=
  Prod.map (clipAtom s e) (clipAtom s e)

theorem clockMerged_clip (e : A ↪ B) :
    clockMerged s ∘ clipClockPair s e = clipAtom s e ∘ clockMerged s := by
  funext z
  simp only [Function.comp_apply,clockMerged,clipClockPair,Prod.map,clipAtom,clockClip_concat]

theorem clipClockPair_trans {C : Type} (e : A ↪ B) (f : B ↪ C) :
    clipClockPair s e ∘ clipClockPair s f = clipClockPair s (e.trans f) := by
  funext z
  have h := congrFun (clipAtom_trans s e f)
  exact Prod.ext (h z.1) (h z.2)

theorem clockRecord_marginal [Fintype A] [DecidableEq A] (Q : ClockJoint A s) (t : ℝ)
    (hs : Summable (clockJointMass s Q)) :
    ClockMarginals s t Q ↔ pushMass Sigma.fst (clockJointMass s Q) = clockRecordWeight s t := by
  have he (a : ClockRecord A s) :
      (∑ U, Q a.1 a.2.1 a.2.2 U) = pushMass Sigma.fst (clockJointMass s Q) a :=
    (recordAtom_sum s Q a).unique (by
      apply (pushMass_indicator Sigma.fst _ hs a).congr_fun
      intro z
      by_cases h : z.1 = a <;> simp [recordAtom,h])
  rw [clockMarginals_iff]
  constructor
  · intro h
    funext a
    exact (he a).symm.trans (h _ _ _)
  · intro h n u m
    exact (he ⟨n,u,m⟩).trans (congrFun h _)

def clockPairClip (e : A ↪ B) (P : ClockPairMass B s) : ClockPairMass A s :=
  pushMass (clipClockPair s e) P

def clockMergedLaw (P : ClockPairMass A s) : ClockJoint A s :=
  fun n u m U => pushMass (clockMerged s) P ⟨⟨n,u,m⟩,U⟩

theorem clockPairClip_trans {C : Type} (e : A ↪ B) (f : B ↪ C)
    {P : ClockPairMass C s} (hs : Summable P) :
    clockPairClip s e (clockPairClip s f P) = clockPairClip s (e.trans f) P := by
  rw [clockPairClip,clockPairClip,pushMass_trans _ _ _ hs,clipClockPair_trans]
  rfl

theorem clockMergedLaw_clip (e : A ↪ B) {P : ClockPairMass B s} (hs : Summable P) :
    clockMergedLaw s (clockPairClip s e P) = projectJoint s e (clockMergedLaw s P) := by
  funext n u m U
  change pushMass (clockMerged s) (pushMass _ P) ⟨⟨n,u,m⟩,U⟩ =
    pushMass (clipAtom s e) (pushMass _ P) ⟨⟨n,u,m⟩,U⟩
  rw [pushMass_trans _ _ _ hs,pushMass_trans _ _ _ hs,clockMerged_clip]

variable [Fintype A] [DecidableEq A] (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ)

def ClockPairLaw (u : ℝ) (Q : ClockJoint A s) (P : ClockPairMass A s) : Prop :=
  (0 ≤ P) ∧ HasSum P 1 ∧
  pushMass (clockFuture s) P = (fun z => clockJointMass s Q z.1 * clockRecordWeight s u z.2) ∧
  (∀ z, 0 < P z → clockContinue s p depth k z.1.2 z.2.1 z.2.2)

def clockPairRun (z : ClockAtom A s × ClockRecord A s) : ClockPair A s :=
  (z.1,⟨z.2,fun b => heatRun p s (clockEncode s z.2.2) (z.1.2 b)⟩)

def clockPairFrom (u : ℝ) (Q : ClockJoint A s) : ClockPairMass A s :=
  pushMass (clockPairRun s p) (fun z => clockJointMass s Q z.1 * clockRecordWeight s u z.2)

theorem clockPairFrom_law (Q : ClockJoint A s) (hQ : 0 ≤ clockJointMass s Q)
    (hm : HasSum (clockJointMass s Q) 1) {u : ℝ}
    (hg : 0 ≤ clockRecordWeight (A := A) s u) (hw : HasSum (clockRecordWeight (A := A) s u) 1) :
    ClockPairLaw s p depth k u Q (clockPairFrom s p u Q) := by
  have hz := hm.summable.mul_of_nonneg hw.summable hQ hg
  refine ⟨fun z => tsum_nonneg (fun a => mul_nonneg (hQ _) (hg _)),
    pushMass_one _ (by simpa only [one_mul] using hm.mul hw hz),?_,?_⟩
  · rw [clockPairFrom,pushMass_trans _ _ _ hz]
    exact pushMass_id _
  intro z h
  obtain ⟨a,rfl,_⟩ := pushMass_pos (clockPairRun s p) _ z h
  exact ⟨a.1.2,fun _ _ _ => rfl,clockFollow_run s p depth k _ _⟩

end
end IsingStability.Stopped
