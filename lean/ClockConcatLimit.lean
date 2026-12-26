import ClockConcatWindow

/-! # Tightness of the two-time laws from the fixed joint marginal -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

variable {A : Type} [Fintype A] [DecidableEq A] {s : Finset ℝ}
    {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {u : ℝ}
    {Q : ClockJoint A s} {P : ClockPairMass A s} {a : ℕ → ClockPairMass A s}

def clockPairBound (Q : ClockJoint A s) (u : ℝ) (z : ClockPair A s) : ℝ :=
  clockJointMass s Q z.1 * clockEnvelope s u z.2

omit [DecidableEq A] in
theorem clockPairBound_summable (hQ : 0 ≤ clockJointMass s Q)
    (hm : HasSum (clockJointMass s Q) 1)
    (hg : 0 ≤ clockRecordWeight (A := A) s u)
    (hw : Summable (clockEnvelope (B := A) s u)) : Summable (clockPairBound Q u) := by
  have hnn : 0 ≤ clockEnvelope (B := A) s u := fun z => hg z.1
  have h := hm.summable.mul_of_nonneg hw hQ hnn
  unfold clockPairBound
  exact h

theorem ClockPairLaw.le (h : ClockPairLaw s p depth k u Q P) (z : ClockPair A s) :
    P z ≤ clockPairBound Q u z := by
  have hl := pushMass_lower (clockFuture s) h.2.1.summable h.1 z
  rw [h.2.2.1] at hl
  exact hl

theorem clockPair_push_limit {B : Type} (f : ClockPair A s → B)
    (hl : ∀ i, ClockPairLaw s p depth k u Q (a i))
    (hb : Summable (clockPairBound Q u))
    (ht : ∀ z, Tendsto (fun i => a i z) atTop (𝓝 (P z))) (b : B) :
    Tendsto (fun i => pushMass f (a i) b) atTop (𝓝 (pushMass f P b)) :=
  clockSum_tendsto (fun i (z : {z // f z = b}) => a i z.val) (fun z => P z.val)
    _ (hb.subtype (fun z => f z = b)) (fun i z => (hl i).1 z.val)
    (fun i z => (hl i).le z.val) (fun z => ht z.val)

theorem clockPairLaw_limit (hl : ∀ i, ClockPairLaw s p depth k u Q (a i))
    (hb : Summable (clockPairBound Q u))
    (ht : ∀ z, Tendsto (fun i => a i z) atTop (𝓝 (P z))) :
    ClockPairLaw s p depth k u Q P := by
  have hn (z) : 0 ≤ P z :=
    ge_of_tendsto (ht z) (Eventually.of_forall fun i => (hl i).1 z)
  have hs : Summable P := Summable.of_nonneg_of_le hn
    (fun z => le_of_tendsto (ht z) (Eventually.of_forall fun i => (hl i).le z)) hb
  refine ⟨hn,?_,?_,?_⟩
  · have hz := clockSum_tendsto a P _ hb (fun i => (hl i).1) (fun i => (hl i).le) ht
    have he : (∑' z, P z) = 1 :=
      tendsto_nhds_unique hz (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
        (hl i).2.1.tsum_eq.symm))
    exact he ▸ hs.hasSum
  · funext b
    exact tendsto_nhds_unique (clockPair_push_limit (clockFuture s) hl hb ht b)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => congrFun (hl i).2.2.1.symm b))
  intro z hz
  obtain ⟨i,hi⟩ := ((ht z).eventually (lt_mem_nhds hz)).exists
  exact (hl i).2.2.2 z hi

end
end IsingStability.Stopped
