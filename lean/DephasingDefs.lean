import FlowBackward

/-!
# Global Z oscillation and continuity of the two budgets
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (O : Block (Spin (TorusSite d L)))

def totalZ := ∑ k, fullZ k O

theorem totalZ_nonneg : 0 ≤ totalZ O := Finset.sum_nonneg fun i _ => fullZ_nonneg i O

theorem totalQ_eq : totalQ O = totalX O + totalZ O := Finset.sum_add_distrib

variable (D : EndBlock (Spin (TorusSite d L)))

theorem flow_totalQ_cont : Continuous (fun t => totalQ (EntryFlow.flow D t O)) :=
  continuous_finsetSum _ fun k _ => flow_fullQ_continuous D O k

theorem flow_fullZ_cont (i : TorusSite d L) :
    Continuous (fun t => fullZ i (EntryFlow.flow D t O)) := by
  have hc : Continuous (fun t => EntryFlow.flow D t O) := by
    apply continuous_matrix
    intro a b
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((EntryFlow.evaluate O a b).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (EntryFlow.op D) t)).continuousAt
  exact (((continuous_const.mul hc).mul continuous_const).sub hc).norm

theorem flow_totalZ_cont : Continuous (fun t => totalZ (EntryFlow.flow D t O)) :=
  continuous_finsetSum _ fun k _ => flow_fullZ_cont O D k

end
end IsingStability.Stopped
