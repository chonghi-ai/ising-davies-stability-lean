import TaggedFTC

/-!
# Integrability of continuous functions on a compact time interval

Two partitions can be compared without sorting a merged list of nodes.
The overlap lengths have the cell lengths as row and column sums.
Uniform continuity therefore makes all fine tagged sums close to one
another. Completeness supplies a limit, including for zero duration.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {T : ℝ} (P Q : TaggedPartition T)

private def cellOverlap (i j : ℕ) : ℝ :=
  (min (P.node (i+1)) (Q.node (j+1)) - min (P.node i) (Q.node (j+1))) -
  (min (P.node (i+1)) (Q.node j) - min (P.node i) (Q.node j))

private theorem cellOverlap_swap (i j : ℕ) :
    cellOverlap P Q i j = cellOverlap Q P j i := by
  unfold cellOverlap
  simp only [min_comm (Q.node _) (P.node _)]
  abel

private theorem cellOverlap_nonneg (i j : ℕ) (hi : i < P.n) (hj : j < Q.n) :
    0 ≤ cellOverlap P Q i j := by
  have hp := (partition_cell P i hi).2.1
  have hq := (partition_cell Q j hj).2.1
  unfold cellOverlap
  rcases le_total (P.node i) (Q.node j) with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hq)]
    exact sub_nonneg.mpr (sub_le_sub (min_le_min_left _ hq) le_rfl)
  · rw [min_eq_right h, min_eq_right (h.trans hp), sub_self, sub_zero]
    exact sub_nonneg.mpr (min_le_min_right _ hp)

private theorem cellOverlap_sum (i : ℕ) (hi : i < P.n) :
    ∑ j ∈ Finset.range Q.n, cellOverlap P Q i j = P.node (i+1) - P.node i := by
  obtain ⟨ha,hab,hb⟩ := partition_cell P i hi
  unfold cellOverlap
  rw [Finset.sum_range_sub (fun j => min (P.node (i+1)) (Q.node j) - min (P.node i) (Q.node j)),
    Q.start, Q.stop, min_eq_left hb, min_eq_left (hab.trans hb),
    min_eq_right ha, min_eq_right (ha.trans hab), sub_self, sub_zero]

private theorem cellOverlap_meet (i j : ℕ) (hi : i < P.n) (hj : j < Q.n)
    (hw : cellOverlap P Q i j ≠ 0) : P.node i ≤ Q.node (j+1) := by
  by_contra! h
  have hp := h.le.trans (partition_cell P i hi).2.1
  have hq := (partition_cell Q j hj).2.1
  apply hw
  rw [cellOverlap, min_eq_right hp, min_eq_right h.le, min_eq_right (hq.trans hp),
    min_eq_right (hq.trans h.le), sub_self, sub_self, sub_self]

private theorem cellOverlap_tags {δ : ℝ} (hp : Fine P (δ/2)) (hq : Fine Q (δ/2))
    (i j : ℕ) (hi : i < P.n) (hj : j < Q.n)
    (hw : cellOverlap P Q i j ≠ 0) : dist (P.tag i) (Q.tag j) < δ := by
  have h₁ := cellOverlap_meet P Q i j hi hj hw
  have h₂ := cellOverlap_meet Q P j i hj hi (by rwa [cellOverlap_swap])
  obtain ⟨hx,hy⟩ := P.tag_mem i hi
  obtain ⟨hu,hv⟩ := Q.tag_mem j hj
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hx,hy,hu,hv,h₁,h₂,hp i hi,hq j hj]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ℝ → Y)

private theorem taggedSum_overlap :
    taggedSum P f = ∑ i ∈ Finset.range P.n, ∑ j ∈ Finset.range Q.n,
      cellOverlap P Q i j • f (P.tag i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_smul, cellOverlap_sum P Q i (Finset.mem_range.mp hi)]

/-- A common uniform modulus bounds the error between any two fine sums. -/
theorem taggedSum_dist_le {δ c : ℝ} (hp : Fine P (δ/2)) (hq : Fine Q (δ/2))
    (ho : ∀ x ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 T,
      dist x y < δ → dist (f x) (f y) < c) :
    dist (taggedSum P f) (taggedSum Q f) ≤ T*c := by
  rw [dist_eq_norm, taggedSum_overlap P Q, taggedSum_overlap Q P]
  conv_lhs =>
    arg 1
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← partition_length P, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← cellOverlap_sum P Q i hi', Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hn := cellOverlap_nonneg P Q i j hi' hj'
  rw [cellOverlap_swap Q P, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hn, ← dist_eq_norm]
  by_cases hw : cellOverlap P Q i j = 0
  · simp [hw]
  exact mul_le_mul_of_nonneg_left (ho _ (partition_tag P i hi') _ (partition_tag Q j hj')
    (cellOverlap_tags P Q hp hq i j hi' hj' hw)).le hn

theorem fine_taggedSum_cauchy (hf : ContinuousOn f (Set.Icc 0 T)) (hT : 0 ≤ T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ P Q : TaggedPartition T, Fine P η → Fine Q η →
      dist (taggedSum P f) (taggedSum Q f) < ε := by
  have ht : 0 < T+1 := by linarith
  have he := div_pos hε ht
  obtain ⟨δ,hδ,ho⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) _ he
  refine ⟨δ/2,half_pos hδ,fun P Q hp hq => (taggedSum_dist_le P Q f hp hq ho).trans_lt ?_⟩
  calc
    T * (ε / (T+1)) < (T+1) * (ε / (T+1)) := mul_lt_mul_of_pos_right (lt_add_one T) he
    _ = ε := mul_div_cancel₀ ε ht.ne'

/-- Integrability on [0,T] in any real Banach space, with no restriction on
the values of the integrand outside the closed interval. -/
theorem continuousOn_hasTaggedIntegral [CompleteSpace Y]
    (hf : ContinuousOn f (Set.Icc 0 T)) (hT : 0 ≤ T) :
    HasTaggedIntegral T f (taggedIntegral T f) := by
  choose A hA using fun n : ℕ =>
    fine_exists (δ := 1 / ((n:ℝ)+1)) hT (by positivity)
  have hmesh (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, Fine (A n) η := by
    have hs : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hs.eventually (gt_mem_nhds hη)] with n hn
    exact fun i hi => (hA n i hi).trans hn
  have hc : CauchySeq (fun n => taggedSum (A n) f) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨η,hη,hb⟩ := fine_taggedSum_cauchy f hf hT ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hmesh η hη)
    exact ⟨N,fun m hm n hn => hb _ _ (hN m hm) (hN n hn)⟩
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have hi : HasTaggedIntegral T f z := by
    intro ε hε
    obtain ⟨η,hη,hb⟩ := fine_taggedSum_cauchy f hf hT _ (half_pos hε)
    obtain ⟨n,hn,ha⟩ := ((hmesh η hη).and (Metric.tendsto_nhds.mp hz _ (half_pos hε))).exists
    refine ⟨η,hη,fun P hp => ?_⟩
    rw [← dist_eq_norm]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hb _ _ hp hn) ha).trans_eq (add_halves ε))
  rwa [hi.integral_eq hT]

theorem continuous_hasTaggedIntegral (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (hT : 0 ≤ T) :
    HasTaggedIntegral T f (taggedIntegral T f) :=
  continuousOn_hasTaggedIntegral f hf.continuousOn hT

end
end IsingStability.Stopped
