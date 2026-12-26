import ProjectClockConvergence

/-!
# Continuity of finite-window projection at fixed clock marginals

All ambient laws share the same marginal on clock records. Repeating
that marginal once for each terminal spin pair gives a summable bound.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

def clockEnvelope (s : Finset ℝ) (t : ℝ) (z : ClockAtom B s) : ℝ :=
  orderedClockMass B t z.1.1 * cellProduct s z.1.2.2

omit [Nonempty B] in
theorem clockEnvelope_le (s : Finset ℝ) (q : ClockJoint B s) {t : ℝ}
    (hq : ∀ n u m U, 0 ≤ q n u m U) (hm : ClockMarginals s t q) (z : ClockAtom B s) :
    clockJointMass s q z ≤ clockEnvelope s t z := by
  rw [clockEnvelope,← (clockMarginals_iff s q t).mp hm _ z.1.2.1 _]
  exact Finset.single_le_sum (f := q _ _ _) (fun _ _ => hq _ _ _ _) (Finset.mem_univ z.2)

theorem clockEnvelope_summable (s : Finset ℝ) (q : ClockJoint B s)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) {t : ℝ}
    (hq : ∀ n u m U, 0 ≤ q n u m U) (hm : ClockMarginals s t q) :
    Summable (clockEnvelope (B := B) s t) := by
  have hn (z : ClockAtom B s) : 0 ≤ clockEnvelope s t z :=
    (hq _ _ _ _).trans (clockEnvelope_le s q hq hm z)
  let c : ℝ := Fintype.card (Bool → Spin B)
  apply HasSum.summable (a := c * 1)
  apply (clockAtom_hasSum s _ hn _).mpr
  refine ((clockEncode_normalized s B hs h1 t).mul_left c).congr_fun fun n => ?_
  simp only [clockEnvelope,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum,c,mul_left_comm]

theorem projectJoint_tendsto (s : Finset ℝ) (e : A ↪ B)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) {t : ℝ}
    (Q : ℕ → ClockJoint B s) (q : ClockJoint B s)
    (hQ : ∀ i n u m U, 0 ≤ Q i n u m U) (hm : ∀ i, ClockMarginals s t (Q i))
    (ht : ∀ n u m U, Tendsto (fun i => Q i n u m U) atTop (𝓝 (q n u m U)))
    (n : ℕ) (u : Fin n → A) (m : Fin n → ↥s) (U : Bool → Spin A) :
    Tendsto (fun i => projectJoint s e (Q i) n u m U) atTop (𝓝 (projectJoint s e q n u m U)) := by
  let E (z : ClockAtom B s) := clipAtom s e z = ⟨⟨n,u,m⟩,U⟩
  have hw := clockEnvelope_summable s (Q 0) hs h1 (hQ 0) (hm 0)
  exact clockSum_tendsto (fun i (a : Subtype E) => clockJointMass s (Q i) a.val)
    (fun a => clockJointMass s q a.val) _ (hw.subtype E)
    (fun i _ => hQ i _ _ _ _) (fun i a => clockEnvelope_le s (Q i) (hQ i) (hm i) a.val)
    (fun _ => ht _ _ _ _)

end
end IsingStability.Stopped

