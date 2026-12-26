import ClockSuffixMerge

/-! # Tightness after an arbitrary past from the fixed joint marginal -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

variable {A X : Type} [Fintype A] [DecidableEq A] {s : Finset ℝ}
    {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {u : ℝ}
    {last : X → Bool → Spin A} {Q : X → ℝ} {P : X × ClockAtom A s → ℝ} {a : ℕ → X × ClockAtom A s → ℝ}

def clockSuffixBound (Q : X → ℝ) (u : ℝ) (z : X × ClockAtom A s) : ℝ :=
  Q z.1 * clockEnvelope s u z.2

omit [DecidableEq A] in
theorem clockSuffixBound_summable (hQ : 0 ≤ Q)
    (hm : HasSum (Q) 1)
    (hg : 0 ≤ clockRecordWeight (A := A) s u)
    (hw : Summable (clockEnvelope (B := A) s u)) : Summable (clockSuffixBound (A := A) (s := s) Q u) := by
  have hnn : 0 ≤ clockEnvelope (B := A) s u := fun z => hg z.1
  have h := hm.summable.mul_of_nonneg hw hQ hnn
  unfold clockSuffixBound
  exact h

theorem ClockSuffixLaw.le (h : ClockSuffixLaw s p depth k last u Q P) (z : X × ClockAtom A s) :
    P z ≤ clockSuffixBound (A := A) (s := s) Q u z := by
  have hl := pushMass_lower (clockPastRecord s) h.2.1.summable h.1 z
  rw [h.2.2.1] at hl
  exact hl

theorem clockSuffix_push_limit {B : Type} (f : X × ClockAtom A s → B)
    (hl : ∀ i, ClockSuffixLaw s p depth k last u Q (a i))
    (hb : Summable (clockSuffixBound (A := A) (s := s) Q u))
    (ht : ∀ z, Tendsto (fun i => a i z) atTop (𝓝 (P z))) (b : B) :
    Tendsto (fun i => pushMass f (a i) b) atTop (𝓝 (pushMass f P b)) :=
  clockSum_tendsto (fun i (z : {z // f z = b}) => a i z.val) (fun z => P z.val)
    _ (hb.subtype (fun z => f z = b)) (fun i z => (hl i).1 z.val)
    (fun i z => (hl i).le z.val) (fun z => ht z.val)

theorem clockSuffixLaw_limit (hl : ∀ i, ClockSuffixLaw s p depth k last u Q (a i))
    (hb : Summable (clockSuffixBound (A := A) (s := s) Q u))
    (ht : ∀ z, Tendsto (fun i => a i z) atTop (𝓝 (P z))) :
    ClockSuffixLaw s p depth k last u Q P := by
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
    exact tendsto_nhds_unique (clockSuffix_push_limit (clockPastRecord s) hl hb ht b)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => congrFun (hl i).2.2.1.symm b))
  intro z hz
  obtain ⟨i,hi⟩ := ((ht z).eventually (lt_mem_nhds hz)).exists
  exact (hl i).2.2.2 z hi

end
end IsingStability.Stopped

