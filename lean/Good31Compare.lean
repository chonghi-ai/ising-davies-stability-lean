import Good31Box
import Good31Order
import ThinSpin
import Censor31Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

variable {d L r : ℕ} {J h β : ℝ} (hl : 2*r+3 ≤ L)

theorem prob_le {m : ℕ} {I : Finset (TorusSite d m)}
    {x y : Spin (TorusSite d m)} {a b : Spin ↥I} (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hxy : x ≤ y) (hab : a ≤ b) (i : ↥I) :
    frozenProb J h β I x i a ≤ frozenProb J h β I y i b := by
  apply torusProb_mono J h β hJ hb i.val
  intro j
  by_cases hj : j ∈ I
  · rw [supportPatch_pos _ _ _ _ hj, supportPatch_pos _ _ _ _ hj]
    exact hab _
  rw [supportPatch_neg _ _ _ _ hj, supportPatch_neg _ _ _ _ hj]
  exact hxy _

def run (d r : ℕ) (J h β : ℝ) (T : ℝ) (b : Bool) :=
  evolveAt (heatQ (frozenProb J h β (phaseCube d r) (fun _ => b))) T
    (spinObs (phaseOrigin d r)) (fun _ => b)

def spread (d r : ℕ) (J h β T : ℝ) :=
  run d r J h β T true - run d r J h β T false

variable (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Spin (TorusSite d L)) {T : ℝ} (hT : 0 ≤ T)

include hJ hb hT
theorem upper :
    Censor.last J h β (area hl d) (centreMap hl d (phaseOrigin d r)) T x ≤ run d r J h β T true := by
  have ho := heat_order _ (frozenProb_mem J h β (area hl d) x)
    (frozenProb_mono J h β hJ hb _ x) T hT (spinObs (centreMap hl d (phaseOrigin d r)))
      (fun _ _ hxy => spinSign_mono (hxy _))
  refine (ho (show (fun i : ↥(area hl d) => x i.val) ≤ (fun _ => true) from
    fun _ => Bool.le_true _)).trans ?_
  exact clock_order true (centreMap hl d).toEmbedding _ _
    (frozenProb_mem _ _ _ _ _) (frozenProb_mem _ _ _ _ _) (fun i a b hab => by
      rw [Equiv.toEmbedding_apply,rule]
      exact prob_le hJ hb (fun _ => Bool.le_true _) hab _) (phaseOrigin d r) T hT

theorem lower :
    run d r J h β T false ≤ Censor.last J h β (area hl d) (centreMap hl d (phaseOrigin d r)) T x := by
  let e := centreMap hl d
  have ho := heat_order _ (frozenProb_mem J h β (area hl d) x)
    (frozenProb_mono J h β hJ hb _ x) T hT (spinObs (e (phaseOrigin d r)))
      (fun _ _ hxy => spinSign_mono (hxy _))
  apply le_trans _ (ho (show (fun _ => false) ≤ (fun i : ↥(area hl d) => x i.val) from
    fun _ => Bool.false_le _))
  have hu := clock_order false e.symm.toEmbedding _ _
    (frozenProb_mem J h β (area hl d) x)
    (frozenProb_mem J h β (phaseCube d r) (fun _ => false)) (fun i a b hab => by
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
      change _ ≤ frozenProb _ _ _ _ _ (centreMap hl d j) a
      rw [rule]
      exact prob_le hJ hb (fun _ => Bool.false_le _) (fun k => by
        have hz := hab (e k)
        rw [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at hz
        exact hz) _)
    (e (phaseOrigin d r)) T hT
  rw [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at hu
  exact hu

end
end IsingStability.Stopped.Good
