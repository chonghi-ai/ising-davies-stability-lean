import PauliFixed

/-!
# Pauli averaging on an arbitrary subset

A sweep over a finite set of spins preserves the support trace in
every spectator sector. Each step fixes a new site and can only
decrease the other oscillations. The fixed algebra identifies the
last observable with the normalized partial trace.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]
    (O : Block (Spin V))

theorem pauli_sweep (s : Finset V) (hs : ∀ i ∈ s, P i) :
    ∃ M : Block (Spin V),
      (∀ i ∈ s, ∀ z, spinAd i z M = M) ∧
      (∀ a b, sectorMean P M a b = sectorMean P O a b) ∧
      (∀ i, fullQ i M ≤ fullQ i O) ∧
      ‖O - M‖ ≤ (1/2:ℝ) * ∑ i ∈ s, fullQ i O := by
  induction s using Finset.induction_on with
  | empty => exact ⟨O, by simp, fun _ _ => rfl, fun _ => le_rfl, by simp⟩
  | @insert i s hi ih =>
    have hpi := hs i (Finset.mem_insert_self _ _)
    obtain ⟨M,hm,ht,hq,hd⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    refine ⟨spinTwirl i M, ?_, ?_, fun j => (spinTwirl_q j i M).trans (hq j), ?_⟩
    · intro j hj z
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact spinTwirl_fix _ _ _
      · rw [spinTwirl_comm, hm j hj]
    · intro a b
      rw [spinTwirl, sectorMean_spinHalf P i hpi, sectorMean_spinHalf P i hpi, ht]
    · rw [Finset.sum_insert hi, mul_add, add_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub O M _).trans (add_le_add hd ?_)
      exact (spinTwirl_sub i M).trans (mul_le_mul_of_nonneg_left (hq i) (by norm_num))

theorem pauli_average_characterization :
    (∀ i, P i → ∀ z, spinAd i z (pauliAverage P O) = pauliAverage P O) ∧
    (∀ i, fullQ i (pauliAverage P O) ≤ fullQ i O) ∧
    ‖O - pauliAverage P O‖ ≤ (1/2:ℝ) * ∑ i ∈ Finset.univ.filter P, fullQ i O := by
  obtain ⟨M,hm,ht,hq,hd⟩ := pauli_sweep P O (Finset.univ.filter P)
    fun _ h => (Finset.mem_filter.mp h).2
  have fix : ∀ i, P i → ∀ z, spinAd i z M = M :=
    fun i hi => hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have he : pauliAverage P O = pauliAverage P M := by
    ext σ τ
    simp only [pauliAverage, Matrix.of_apply, ht]
  rw [he, spinAd_fixed_average P M fix]
  exact ⟨fix, hq, hd⟩

theorem pauliAverage_fixed (i : V) (hi : P i) (z : Bool) :
    spinAd i z (pauliAverage P O) = pauliAverage P O :=
  (pauli_average_characterization P O).1 i hi z

theorem pauliAverage_q (i : V) : fullQ i (pauliAverage P O) ≤ fullQ i O :=
  (pauli_average_characterization P O).2.1 i

theorem pauli_average_bound :
    ‖O - pauliAverage P O‖ ≤ (1/2:ℝ) * ∑ i ∈ Finset.univ.filter P, fullQ i O :=
  (pauli_average_characterization P O).2.2

end
end IsingStability.Stopped
