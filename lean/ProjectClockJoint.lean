import ProjectClockPush

/-! # Projection preserves the entire clock marginal and each terminal disagreement -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {A B : Type} (s : Finset ℝ)

theorem recordAtom_nonneg (a b : ClockRecord A s) : 0 ≤ recordAtom s a b := by
  unfold recordAtom
  split <;> simp

variable [Fintype A] [DecidableEq A]

theorem recordAtom_sum (q : ClockJoint A s) (a : ClockRecord A s) :
    HasSum (fun z : ClockAtom A s => clockJointMass s q z * recordAtom s a z.1)
      (∑ U, q a.1 a.2.1 a.2.2 U) := by
  have he (z : ClockAtom A s) (hz : z.1 ≠ a) :
      clockJointMass s q z * recordAtom s a z.1 = 0 := by
    rw [recordAtom,ite_eq_right hz,mul_zero]
  let f : ClockAtom A s → ℝ := fun z => clockJointMass s q z * recordAtom s a z.1
  have hd : Summable f := by
    apply summable_of_ne_finset_zero (s := Finset.univ.image (fun U => (⟨a,U⟩ : ClockAtom A s)))
    intro z hz
    apply he
    rcases z with ⟨b,U⟩
    change b ≠ a
    rintro rfl
    exact hz (Finset.mem_image.mpr ⟨U,Finset.mem_univ _,rfl⟩)
  have hc := hd.hasSum.sigma (g := fun b => ∑ U, f ⟨b,U⟩) (fun _ => hasSum_fintype _)
  have h := hc.unique (hasSum_single a (fun b hb =>
    Finset.sum_eq_zero (fun U _ => he ⟨b,U⟩ hb)))
  rw [show (∑ U, q a.1 a.2.1 a.2.2 U) = ∑' z, f z by
    rw [h]
    simp [clockJointMass,recordAtom]]
  exact hd.hasSum

variable [Fintype B] [DecidableEq B] (e : A ↪ B) (Q : ClockJoint B s)

theorem projectJoint_marginals [Nonempty B] (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    {t : ℝ} (hQ : ∀ n u m U, 0 ≤ Q n u m U) (hm : ClockMarginals s t Q) :
    ClockMarginals s t (projectJoint s e Q) := by
  apply (clockMarginals_iff _ _ _).mpr
  intro k u m
  let a : ClockRecord A s := ⟨k,u,m⟩
  apply (recordAtom_sum s (projectJoint s e Q) a).unique
  apply projectJoint_test s e Q (clockJointMass_summable s Q hs h1 hQ hm)
    (fun z => recordAtom s a z.1)
  apply (clockAtom_hasSum s _ (fun z => mul_nonneg (hQ _ _ _ _) (recordAtom_nonneg s _ _)) _).mpr
  refine (clockClip_mass s e hs h1 t a).congr_fun fun n => ?_
  simp only [clockSlice,Function.comp_apply,clipAtom,← Finset.sum_mul,
    (clockMarginals_iff s Q t).mp hm,Finset.mul_sum,mul_assoc]

theorem projectJoint_moment (hu : Summable (clockJointMass s Q)) (x : A)
    (hQ : ∀ n u m U, 0 ≤ Q n u m U) {c : ℝ}
    (h : HasSum (fun n => ∑ u, ∑ m, terminalMoment (e x) (Q n u m)) c) :
    HasSum (fun n => ∑ u, ∑ m, terminalMoment x (projectJoint s e Q n u m)) c := by
  apply (clockAtom_hasSum s
    (fun z => clockJointMass s (projectJoint s e Q) z * terminalEvent x z.2)
    (fun _ => mul_nonneg (projectJoint_nonneg s e Q hQ _ _ _ _) (terminalEvent_bounds _ _).1) _).mp
  apply projectJoint_test s e Q hu (fun z => terminalEvent x z.2)
  exact (clockAtom_hasSum s _ (fun z => mul_nonneg (hQ _ _ _ _) (terminalEvent_bounds x _).1) _).mpr h

end
end IsingStability.Stopped

