import TaggedIntegral
import BlockFlow
import PositiveExp

/-!
# Linear maps and positivity for tagged integrals

Continuous real-linear maps commute with tagged sums and their limits.
For the matrix-valued stopped identity this gives both individual complex
entries and an order statement for positive integrands. The interval may
have length zero and the tags may be either endpoint of a cell.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Linear
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ} {f : ℝ → X} {z : X}

theorem taggedSum_map (P : TaggedPartition T) (f : ℝ → X) (L : X →L[ℝ] Y) :
    taggedSum P (fun s => L (f s)) = L (taggedSum P f) := by
  simp only [taggedSum, map_sum, map_smul]

theorem HasTaggedIntegral.map (h : HasTaggedIntegral T f z) (L : X →L[ℝ] Y) :
    HasTaggedIntegral T (fun s => L (f s)) (L z) := by
  intro ε hε
  obtain ⟨η, hη, hL⟩ := Metric.continuous_iff.mp L.continuous z ε hε
  obtain ⟨δ, hδ, hf⟩ := h η hη
  refine ⟨δ, hδ, fun P hP => ?_⟩
  rw [taggedSum_map, ← dist_eq_norm]
  apply hL
  rw [dist_eq_norm]
  exact hf P hP

theorem HasTaggedIntegral.map_eq (h : HasTaggedIntegral T f z) (hT : 0 ≤ T) (L : X →L[ℝ] Y) :
    taggedIntegral T (fun s => L (f s)) = L (taggedIntegral T f) := by
  rw [(h.map L).integral_eq hT, h.integral_eq hT]

theorem HasTaggedIntegral.zero_time (f : ℝ → X) : HasTaggedIntegral 0 f 0 := by
  intro ε hε
  refine ⟨1, one_pos, fun P _ => ?_⟩
  have hz : taggedSum P f = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨ha, hb, hc⟩ := partition_cell P i (Finset.mem_range.mp hi)
    rw [le_antisymm (hc.trans ha) hb, sub_self, zero_smul]
  simpa only [hz, sub_zero, norm_zero] using hε

theorem HasTaggedIntegral.zero_fun (hT : 0 ≤ T) :
    HasTaggedIntegral T (fun _ => (0 : X)) 0 := by
  intro ε hε
  refine ⟨T + 1, add_pos_of_nonneg_of_pos hT one_pos, fun P _ => ?_⟩
  simpa only [taggedSum, smul_zero, Finset.sum_const_zero, sub_zero, norm_zero] using hε

theorem taggedIntegral_zero_time (f : ℝ → X) : taggedIntegral 0 f = 0 :=
  (HasTaggedIntegral.zero_time f).integral_eq le_rfl

theorem taggedIntegral_zero_fun (hT : 0 ≤ T) : taggedIntegral T (fun _ => (0 : X)) = 0 :=
  (HasTaggedIntegral.zero_fun hT).integral_eq hT

/-- Every tagged sum belongs to the cone. Existence of arbitrarily fine
partitions and closedness then give the same conclusion at the limit. -/
theorem HasTaggedIntegral.mem_closed_cone (h : HasTaggedIntegral T f z) (hT : 0 ≤ T)
    {C : Set X} (hc : IsClosed C) (hzero : (0 : X) ∈ C)
    (hadd : ∀ x y : X, x ∈ C → y ∈ C → x + y ∈ C)
    (hsmul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C)
    (hf : ∀ s ∈ Set.Icc 0 T, f s ∈ C) : z ∈ C := by
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hz⟩ := h ε hε
  obtain ⟨P, hP⟩ := fine_exists hT hδ
  refine ⟨taggedSum P f, ?_, ?_⟩
  · unfold taggedSum
    refine Finset.sum_induction _ (fun x => x ∈ C) hadd hzero ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact hsmul _ (sub_nonneg.mpr (partition_cell P i hi').2.1)
      _ (hf _ (partition_tag P i hi'))
  · rw [dist_comm, dist_eq_norm]
    exact hz P hP

end Linear

section Blocks
variable {I J W : Type} [Fintype I] [Fintype W] {T : ℝ}
    {f : ℝ → I → Block W} {z : I → Block W}

/-- In particular this allows one to take a marginal after integration. -/
theorem HasTaggedIntegral.map_blocks [Fintype J]
    (h : HasTaggedIntegral T (fun s => encodeB (f s)) (encodeB z))
    (L : (I → Block W) →ₗ[ℝ] (J → Block W)) :
    HasTaggedIntegral T (fun s => encodeB (L (f s))) (encodeB (L z)) :=
  h.map (blockCLM L)

theorem HasTaggedIntegral.entry
    (h : HasTaggedIntegral T (fun s => encodeB (f s)) (encodeB z))
    (i : I) (a b : W) : HasTaggedIntegral T (fun s => f s i a b) (z i a b) :=
  h.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I × W × W => ℂ) (i,a,b))

theorem HasTaggedIntegral.entry_eq
    (h : HasTaggedIntegral T (fun s => encodeB (f s)) (encodeB z)) (hT : 0 ≤ T)
    (i : I) (a b : W) :
    taggedIntegral T (fun s => f s i a b) = z i a b :=
  (h.entry i a b).integral_eq hT

/-- Positivity transfers separately at each output label. -/
theorem HasTaggedIntegral.block_psd
    (h : HasTaggedIntegral T (fun s => encodeB (f s)) (encodeB z)) (hT : 0 ≤ T)
    (hf : ∀ s ∈ Set.Icc 0 T, ∀ i, psd (f s i)) (i : I) : psd (z i) := by
  let pick : BVec I W → EntryFlow.Coords W := fun v j => v (i,j)
  have hp : Continuous pick := continuous_pi fun j => continuous_apply (i,j)
  exact h.mem_closed_cone hT (EntryFlow.psd_closed.preimage hp) psd_zero
    (fun _ _ hx hy => psd_add hx hy)
    (fun _ hr _ hx => psd_smul hr hx)
    (fun s hs => hf s hs i)

end Blocks
end
end IsingStability.Stopped
