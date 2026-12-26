import ExactZero

/-!
# The second case of Proposition 6.3 with equality

At zero field in dimension one, the two neighbours are distinct even
on the three-cycle. Their spin sum belongs to {-2,0,2}, so the heat-bath
mean is linear on every possible input. Translation invariance then
closes the scalar equation exactly.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {b : ℕ}

theorem two_spin_mean (J β : ℝ) (u v : Bool) :
    Real.tanh (β * (J * (spinSign u + spinSign v))) =
      Real.tanh (2*β*J) / 2 * (spinSign u + spinSign v) := by
  cases u <;> cases v <;> norm_num [spinSign]
  all_goals rw [show β * (J * 2) = 2*β*J by ring]

theorem heatQ_chain (hb : 3 ≤ b) (J β : ℝ) (i : TorusSite 1 b) :
    heatQ (torusProb J 0 β) (spinObs i) =
      (Real.tanh (2*β*J)/2) • (∑ j ∈ torusNbr i, spinObs j) - spinObs i := by
  obtain ⟨j,k,hjk,he⟩ := Finset.card_eq_two.mp
    (show (torusNbr i).card = 2 by simpa using torusNbr_card hb i)
  funext σ
  rw [heatQ_spin, torusProb, isingProb_tanh, graphField, add_zero, he,
    Finset.sum_pair hjk, Finset.sum_pair hjk, two_spin_mean]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, spinObs, smul_eq_mul]
  ring

theorem uTorus_chain (hb : 3 ≤ b) (J β t : ℝ) :
    uTorus 1 b hb J 0 β t = Real.exp (-(1-Real.tanh (2*β*J))*t) := by
  refine spin_rate_solution _ _ (uTorus_zero _ _ hb _ _ _) ?_ t
  intro s
  let i : TorusSite 1 b := fun _ => ⟨0,by omega⟩
  apply (spinContrast_deriv (torusProb J 0 β) (spinObs i) s).congr_deriv
  rw [heatQ_chain hb, map_sub, map_smul, map_sum]
  simp only [spinContrast_spin, ← uTorus_eq hb J 0 β s, Finset.sum_const,torusNbr_card hb,
    smul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

theorem chain_rate_pos (J β : ℝ) : 0 < 1 - Real.tanh (2*β*J) :=
  sub_pos.mpr (Real.tanh_lt_one _)

theorem uInfinity_chain (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    uInfinity 1 J 0 β t = Real.exp (-(1-Real.tanh (2*β*J))*t) :=
  uInfinity_of_constant_sides one_pos J 0 β hJ hβ t ht _
    (fun _ hb => uTorus_chain hb J β t)

theorem chain_relaxation (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    GapRelaxation (uInfinity 1 J 0 β) := by
  refine ⟨1,_,one_pos,chain_rate_pos J β, fun t ht => ?_⟩
  rw [uInfinity_chain J β hJ hβ t ht, one_mul]

theorem chain_stability (J β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    StableForAllBudgets 1 J 0 β κ :=
  stability_of_classical_relaxation one_pos J 0 β hJ hβ κ hk (chain_relaxation J β hJ hβ)

theorem chain_marked (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (g : ℝ → ℝ) (hg : MarkedClockInput 1 J 0 β g) (t : ℝ) (ht : 0 ≤ t) :
    g t = Real.exp (-(1-Real.tanh (2*β*J))*t) :=
  (marked_identification one_pos J 0 β hJ hβ g hg t ht).trans
    (uInfinity_chain J β hJ hβ t ht)

end
end IsingStability.Stopped

