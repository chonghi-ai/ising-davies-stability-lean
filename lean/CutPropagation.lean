import Lemma33
import TorusPerturbation

/-!
# The actual cut is a member of the propagation family

Both the physical Davies part and each retained perturbation act in
the same global spin basis after the change of chart. No agreement of
the retained lists at different centres is required.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem chartEvolution_eq_global {C S E V : Type}
    [Fintype C] [Fintype S] [Fintype E] [Fintype V]
    [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]
    (e : Vertex C S E ≃ V) (D : EndBlock (Basis3 C S E)) (hD : IsGKLS D)
    (t : ℝ) (O : Block (Spin V)) :
    chartEvolution e D t O =
      EntryFlow.flow (observableDual (relabelOp (ballChart e) D)) t O := by
  rw [chartEvolution, observableDual_relabel _ D hD]

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]

theorem torus_cut_generator (j : TorusSite d L) :
    relabelOp (torusChart j R)
      (cutGen (torusShell d L hL j R) J h β κ (cutPerturbation (torusDepth j) R P K ε)) =
    familyGen J h β κ ε P K (outsideTerms j R P) := by
  rw [cutGen, familyGen, ← relabel_torus_sites hL j R, ← relabel_torus_perturbation j R P K ε,
    relabelOp, map_add]
  rfl

variable (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))

include hk he hK in
theorem torus_cut_evolution (j : TorusSite d L) (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    torusCutFlow hL R J h β κ ε P K j t O =
      EntryFlow.flow (observableDual (familyGen J h β κ ε P K (outsideTerms j R P))) t O := by
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  rw [← torus_cut_generator hL R]
  exact chartEvolution_eq_global (depthChart (torusDepth j) R) _
    (cutGen_gkls (torusShell d L hL j R) J h β κ _ hk hB) t O

include hk he he1 hK in
theorem cut_common_propagation (T : ℝ) (O : Block (Spin (TorusSite d L))) :
    CommonPropagation (torusCutFlow hL R J h β κ ε P K) R T O
      (propMatrix κ P (perturbWeight P K)) := by
  intro j t ht k _
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact family_pointwise J h β κ ε P K hk he he1 hK _ t ht.1 O k

include hk he he1 hK in
theorem cut_reduced_propagation (T : ℝ) (O : Block (Spin (TorusSite d L))) :
    CommonPropagation (torusCutFlow hL R J h β κ ε P K) R T O
      (reducedMatrix P (perturbWeight P K)) := by
  intro j t ht k _
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact reduced_pointwise J h β κ ε P K hk he he1 hK _ t ht.1 O k

end
end IsingStability.Stopped
