import ProjectClockThinning

/-!
# Countable pushforward of a law on records and terminal configurations

We sum on fibres of the joint map. All iterated real sums are justified
using summability or nonnegativity.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type}

def pushMass (f : A → B) (u : A → ℝ) (b : B) : ℝ :=
  ∑' a : {a // f a = b}, u a.val

theorem pushMass_test (f : A → B) (u : A → ℝ) (hu : Summable u)
    (F : B → ℝ) {c : ℝ} (h : HasSum (fun a => u a * F (f a)) c) :
    HasSum (fun b => pushMass f u b * F b) c := by
  apply ((Equiv.sigmaFiberEquiv f).hasSum_iff.mpr h).sigma
  intro b
  refine ((hu.subtype (fun a => f a = b)).hasSum.mul_right (F b)).congr_fun fun a => ?_
  change u a.val * F (f a.val) = u a.val * F b
  rw [a.property]

theorem pushMass_pos (f : A → B) (u : A → ℝ) (b : B) (hb : 0 < pushMass f u b) :
    ∃ a, f a = b ∧ 0 < u a := by
  by_contra! h
  exact hb.not_ge (tsum_nonpos (fun a : {a // f a = b} => h a.val a.property))

theorem sum_finite_fibers {C : A → Type} [∀ i, Fintype (C i)] (f : (Σ i, C i) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (c : ℝ) :
    HasSum f c ↔ HasSum (fun i => ∑ y, f ⟨i,y⟩) c := by
  constructor
  · intro h
    exact h.sigma (fun i => hasSum_fintype _)
  · intro h
    refine h.sigma_of_hasSum (fun i => hasSum_fintype _) ?_
    apply (summable_sigma_of_nonneg hf).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype] using h.summable⟩

abbrev ClockAtom (A : Type) (s : Finset ℝ) := Σ _ : ClockRecord A s, Bool → Spin A

variable (s : Finset ℝ) (e : A ↪ B) (Q : ClockJoint B s)

def clockJointMass (q : ClockJoint A s) (z : ClockAtom A s) : ℝ :=
  q z.1.1 z.1.2.1 z.1.2.2 z.2

def clipAtom (z : ClockAtom B s) : ClockAtom A s :=
  ⟨clockClip s e z.1, fun b => z.2 b ∘ e⟩

def projectJoint : ClockJoint A s :=
  fun n u m U => pushMass (clipAtom s e) (clockJointMass s Q) ⟨⟨n,u,m⟩,U⟩

theorem projectJoint_nonneg (hQ : ∀ n u m U, 0 ≤ Q n u m U) :
    ∀ n u m U, 0 ≤ projectJoint s e Q n u m U := by
  intro n u m U
  exact tsum_nonneg fun _ => hQ _ _ _ _

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem clockAtom_hasSum (f : ClockAtom A s → ℝ) (hf : ∀ z, 0 ≤ f z) (c : ℝ) :
    HasSum f c ↔ HasSum (fun n => ∑ u, ∑ m, ∑ U, f ⟨⟨n,u,m⟩,U⟩) c := by
  rw [sum_finite_fibers f hf, sum_finite_fibers _ (fun _ => Finset.sum_nonneg (fun _ _ => hf _))]
  simp only [Fintype.sum_prod_type]

theorem clockJointMass_summable [Nonempty B] (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    {t : ℝ} (hQ : ∀ n u m U, 0 ≤ Q n u m U) (hm : ClockMarginals s t Q) :
    Summable (clockJointMass s Q) :=
  ((clockAtom_hasSum s (clockJointMass s Q) (fun _ => hQ _ _ _ _) 1).mpr
    (clockJoint_normalized s Q t hm hs h1)).summable

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem projectJoint_test (hu : Summable (clockJointMass s Q)) (F : ClockAtom A s → ℝ)
    {c : ℝ} (h : HasSum (fun z => clockJointMass s Q z * F (clipAtom s e z)) c) :
    HasSum (fun z => clockJointMass s (projectJoint s e Q) z * F z) c :=
  pushMass_test _ _ hu F h

end
end IsingStability.Stopped

