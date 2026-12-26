import RestrictedFlow

/-!
# Tagged Riemann integration on a nonnegative time interval

Every finite partition, with arbitrary tags in its closed cells, is used.
Degenerate cells contribute zero and allow T = 0. A partition has no
conditions on node or tag values beyond its last used index.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

structure TaggedPartition (T : ℝ) where
  n : ℕ
  node : ℕ → ℝ
  tag : ℕ → ℝ
  start : node 0 = 0
  stop : node n = T
  tag_mem : ∀ i, i < n → tag i ∈ Set.Icc (node i) (node (i + 1))

def Fine {T : ℝ} (P : TaggedPartition T) (δ : ℝ) : Prop :=
  ∀ i, i < P.n → P.node (i+1) - P.node i < δ

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def taggedSum {T : ℝ} (P : TaggedPartition T) (f : ℝ → Y) : Y :=
  ∑ i ∈ Finset.range P.n, (P.node (i+1) - P.node i) • f (P.tag i)

def HasTaggedIntegral (T : ℝ) (f : ℝ → Y) (z : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P : TaggedPartition T, Fine P δ → ‖taggedSum P f - z‖ < ε

/-- Use this value through HasTaggedIntegral.integral_eq on T ≥ 0. -/
def taggedIntegral (T : ℝ) (f : ℝ → Y) : Y :=
  if h : ∃ z, HasTaggedIntegral T f z then Classical.choose h else 0

theorem partition_mono {T : ℝ} (P : TaggedPartition T) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ P.n) : P.node i ≤ P.node j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht := P.tag_mem j hj
    exact (ih (Nat.le_of_lt hj)).trans (ht.1.trans ht.2)

theorem partition_cell {T : ℝ} (P : TaggedPartition T) (i : ℕ) (hi : i < P.n) :
    0 ≤ P.node i ∧ P.node i ≤ P.node (i+1) ∧ P.node (i+1) ≤ T := by
  have ha := partition_mono P (Nat.zero_le i) hi.le
  have hb := partition_mono P (Nat.succ_le_of_lt hi) le_rfl
  rw [P.start] at ha
  rw [P.stop] at hb
  exact ⟨ha, partition_mono P (Nat.le_succ i) hi, hb⟩

theorem partition_length {T : ℝ} (P : TaggedPartition T) :
    (∑ i ∈ Finset.range P.n, (P.node (i+1) - P.node i)) = T := by
  rw [Finset.sum_range_sub, P.stop, P.start, sub_zero]

theorem partition_tag {T : ℝ} (P : TaggedPartition T) (i : ℕ) (hi : i < P.n) :
    P.tag i ∈ Set.Icc 0 T := by
  obtain ⟨a,_,b⟩ := partition_cell P i hi
  have ht := P.tag_mem i hi
  exact ⟨a.trans ht.1, ht.2.trans b⟩

/-- Uniform partitions with left endpoint tags suffice to test nonvacuity. -/
theorem fine_exists {T δ : ℝ} (hT : 0 ≤ T) (hd : 0 < δ) :
    ∃ P : TaggedPartition T, Fine P δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg hT hd.le) hn
  have hs : T / n < δ := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn)
  let P : TaggedPartition T :=
    { n := n
      node := fun i => i * (T / n)
      tag := fun i => i * (T / n)
      start := by simp
      stop := mul_div_cancel₀ T hn'.ne'
      tag_mem := by
        intro i _
        refine ⟨le_rfl, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact le_add_of_nonneg_right (div_nonneg hT hn'.le) }
  refine ⟨P, fun i _ => ?_⟩
  change ((i+1 : ℕ) : ℝ) * (T / n) - (i : ℝ) * (T / n) < δ
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
  exact hs

variable {T : ℝ} {f : ℝ → Y} {z w : Y}

theorem HasTaggedIntegral.unique (hz : HasTaggedIntegral T f z) (hw : HasTaggedIntegral T f w)
    (hT : 0 ≤ T) : z = w := by
  by_contra hne
  have he : 0 < ‖z - w‖ / 2 := half_pos (norm_sub_pos_iff.mpr hne)
  obtain ⟨δ, hδ, hz'⟩ := hz _ he
  obtain ⟨η, hη, hw'⟩ := hw _ he
  obtain ⟨P, hP⟩ := fine_exists hT (lt_min hδ hη)
  have h₁ := hz' P (fun i hi => lt_of_lt_of_le (hP i hi) (min_le_left _ _))
  have h₂ := hw' P (fun i hi => lt_of_lt_of_le (hP i hi) (min_le_right _ _))
  have h := norm_sub_le (taggedSum P f - w) (taggedSum P f - z)
  rw [sub_sub_sub_cancel_left] at h
  linarith

theorem HasTaggedIntegral.integral_eq (hz : HasTaggedIntegral T f z) (hT : 0 ≤ T) :
    taggedIntegral T f = z := by
  have hex : ∃ y, HasTaggedIntegral T f y := ⟨z,hz⟩
  rw [taggedIntegral, dite_eq_left hex]
  exact HasTaggedIntegral.unique (Classical.choose_spec hex) hz hT

/-- The integral ignores all function values outside the closed interval. -/
theorem HasTaggedIntegral.congr {g : ℝ → Y} (hz : HasTaggedIntegral T f z)
    (h : Set.EqOn f g (Set.Icc 0 T)) : HasTaggedIntegral T g z := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hz ε hε
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have he : taggedSum P f = taggedSum P g := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h (partition_tag P i (Finset.mem_range.mp hi))]
  rw [← he]
  exact hb P hP

theorem taggedSum_const (P : TaggedPartition T) (v : Y) :
    taggedSum P (fun _ => v) = T • v := by
  rw [taggedSum, ← Finset.sum_smul, partition_length]

theorem hasTaggedIntegral_const (T : ℝ) (v : Y) :
    HasTaggedIntegral T (fun _ => v) (T • v) := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun P _ => ?_⟩
  rwa [taggedSum_const, sub_self, norm_zero]

theorem taggedIntegral_const (hT : 0 ≤ T) (v : Y) :
    taggedIntegral T (fun _ => v) = T • v :=
  (hasTaggedIntegral_const T v).integral_eq hT

/-- Uniform mesh with the tag at the right endpoint of each cell. -/
def rightPartition (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : 0 < n) : TaggedPartition T where
  n := n
  node i := (i : ℝ) * (T / n)
  tag i := ((i : ℝ) + 1) * (T / n)
  start := by simp
  stop := mul_div_cancel₀ T (by positivity)
  tag_mem i _ := by
    rw [Set.mem_Icc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩

def rightSum (T : ℝ) (f : ℝ → Y) (n : ℕ) : Y :=
  ∑ i ∈ Finset.range n, (T / n) • f (((i : ℝ) + 1) * (T / n))

theorem taggedSum_right (hT : 0 ≤ T) (n : ℕ) (hn : 0 < n) (f : ℝ → Y) :
    taggedSum (rightPartition T hT n hn) f = rightSum T f n := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((i+1 : ℕ) : ℝ) * (T / n) - (i : ℝ) * (T / n)) • f (((i : ℝ) + 1) * (T / n)) = _
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]

/-- Every uniform right-endpoint sum tends to the same value defined by
the all-partitions criterion. This implication also covers T = 0. -/
theorem HasTaggedIntegral.tendsto_right (hz : HasTaggedIntegral T f z) (hT : 0 ≤ T) :
    Filter.Tendsto (rightSum T f) Filter.atTop (nhds z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := hz ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (T / δ)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hx : T / δ < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg hT hδ.le) hx
  have hn' : 0 < n := by exact_mod_cast hp
  have hs : T / n < δ := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hx)
  rw [dist_eq_norm, ← taggedSum_right hT n hn']
  apply hb
  intro i _
  change ((i+1 : ℕ) : ℝ) * (T / n) - (i : ℝ) * (T / n) < δ
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
  exact hs

end
end IsingStability.Stopped
