import VolterraComparison
import Lemma41

/-!
# Bridge from the local integral inequality to the stopped sum

Continuity, the initial condition, comparison, and matrix estimates
are proved here. The input left to the local-generator argument is
the integral inequality before Gronwall comparison in Lemma 3.3.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem flow_fullQ_continuous {V : Type} [Fintype V] [DecidableEq V]
    (D : EndBlock (Spin V)) (O : Block (Spin V)) (k : V) :
    Continuous (fun t => fullQ k (EntryFlow.flow D t O)) := by
  have hc : Continuous (fun t => EntryFlow.flow D t O) := by
    apply continuous_matrix
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((EntryFlow.evaluate O i j).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (EntryFlow.op D) t)).continuousAt
  unfold fullQ fullX fullZ
  exact (((continuous_const.mul hc).mul continuous_const).sub hc).norm.add
    (((continuous_const.mul hc).mul continuous_const).sub hc).norm

theorem entryFlow_at_zero {V : Type} [Fintype V] (D : EndBlock V) (O : Block V) :
    EntryFlow.flow D 0 O = O := by
  ext i j
  refine (EntryFlow.hasSum D 0 O i j).unique ?_
  have ht (n : ℕ) : ((0:ℝ)^n / n.factorial) • ((D ^ n) O i j) =
      if n = 0 then O i j else 0 := by
    cases n <;> simp
  simp only [ht]
  exact hasSum_ite_eq 0 _

variable {d L b : ℕ}

def CutVolterra (F : CutFamily d L) (T : ℝ) (O : Block (Spin (TorusSite d L)))
    (M : Matrix (TorusSite d L) (TorusSite d L) ℝ) : Prop :=
  ∀ j, ∀ t ∈ Set.Icc 0 T, ∀ k, ∃ z : ℝ,
    HasTaggedIntegral t (fun s => ∑ l, M k l * fullQ l (F j s O)) z ∧
    fullQ k (F j t O) ≤ fullQ k O + z

theorem common_of_volterra (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
    (M : Matrix (TorusSite d L) (TorusSite d L) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hv : CutVolterra (torusCutFlow hL R J h β κ ε P K) T O M) :
    CommonPropagation (torusCutFlow hL R J h β κ ε P K) R T O M := by
  let F := torusCutFlow hL R J h β κ ε P K
  intro j t ht k _
  have h0 : F j 0 O = O := entryFlow_at_zero _ _
  have hc (i) : Continuous (fun s => fullQ i (F j s O)) := flow_fullQ_continuous _ O i
  have h := volterra_comparison M hM T hT (fun s i => fullQ i (F j s O))
    (fun i => (hc i).continuousOn)
    (fun s hs i => by rw [h0]; exact hv j s hs i) t ht k
  rw [h0] at h
  exact h

theorem torus_stopped_of_volterra (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
    (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
    (w : A → ℝ) (H : ℝ) (hw : ∀ a, 0 ≤ w a) (hH : 0 ≤ H) (hload : WeightBound P w H)
    (hv : CutVolterra (torusCutFlow (by omega) R J h β κ ε P K) T O (propMatrix κ P w))
    (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (propRate d κ H) :=
  torus_stopped_comparison hd R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO
    w H hw hH hload (common_of_volterra _ R J h β κ ε P K T hT O _
      (propMatrix_nonneg κ P w hk hw) hv) o

end
end IsingStability.Stopped
