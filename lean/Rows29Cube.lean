import Rows29Defs
import Ghost27Entries

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d r : ℕ} {K : ℝ}

theorem face_cost (z : ↥(cube d (r+1))) (u : ℝ) :
    (∑ k : Fin d × Bool, if phaseMove z.val k ∈ cube d (r+1) then 0 else u) =
      ((faces r z.val).card : ℝ) * u := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.sum_const, faces, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have ha := embed_val z i
  have hb := abs_le.mp ((cube_mem z.val).mp z.property i)
  rw [Fintype.sum_bool]
  simp only [abs_eq_max_neg,step_tests,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> first | omega | simp
  all_goals intro; omega

theorem phi_test (d r : ℕ) (K : ℝ) : phi (cube d (r+1)) K = test d r K := by
  unfold phi test faceSum
  congr 1
  have hs : shell d r ⊆ cube d (r+1) := Finset.sdiff_subset
  symm
  refine Eq.trans ?_ (Finset.sum_subset (f := fun z => ∑ k : Fin d × Bool,
    if phaseMove z k ∈ cube d (r+1) then (0:ℝ) else finiteCorr K (cube d (r+1)) 0 z)
      hs ?_)
  · exact Finset.sum_congr rfl fun z hz => (face_cost (r := r) ⟨z,hs hz⟩ _).symm
  intro z hz hn
  have he : z ∈ cube d r := by
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hz,h⟩)
  exact Finset.sum_eq_zero fun k _ => ite_eq_left (move_cube he k)

theorem test_flux (hK : 0 ≤ K) (d r : ℕ) : test d r K ≤ flux d r K := by
  have ha := finiteCorr_nonneg hK (cube d (r+1)) 0
  refine (mul_le_mul_of_nonneg_left (face_bound ha r) (tanh_bounds hK).1).trans ?_
  rw [← mul_assoc, mul_comm (Real.tanh K)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (tanh_bounds hK).2 (Nat.cast_nonneg d)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) hK))
    (Finset.sum_nonneg fun _ _ => ha _)

theorem test_zero (hK : 0 ≤ K) (hs : Summable (G (d := d) K)) :
    Tendsto (fun r => test d r K) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (flux_zero hK hs)
    (fun _ => test_nonneg _ _ hK) (fun _ => test_flux hK _ _)

theorem test_eventual (hK : 0 ≤ K) (hs : Summable (G (d := d) K)) :
    ∀ᶠ r in atTop, test d r K < 1 :=
  (test_zero hK hs).eventually (gt_mem_nhds zero_lt_one)

end
end IsingStability.Stopped.Susc.Free.SL
