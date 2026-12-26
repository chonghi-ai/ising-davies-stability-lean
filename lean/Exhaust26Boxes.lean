import Borel26Tend

/-! # Increasing finite windows and the zero-time slice -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


def trunc (A : Set (Point d)) (n : ℕ) := A ∩ cellBox d n (horizon n)

theorem trunc_mono (A : Set (Point d)) : Monotone (trunc A) := by
  intro m n h p hp
  obtain ⟨ha,⟨h₁,h₂⟩,x,hx,_⟩ := hp
  exact ⟨ha,⟨h₁,h₂.trans (show horizon m ≤ horizon n from (show (m:ℝ) ≤ (n:ℝ) from Nat.cast_le.mpr h))⟩,
    clockInclude d h x,by rw [latticeSite_include,hx],Set.mem_univ _⟩

theorem trunc_meas {A : Set (Point d)} (ha : MeasurableSet A) (n : ℕ) :
    MeasurableSet (trunc A n) := ha.inter (cellBox_measurable _ _ _)

theorem trunc_cover (A : Set (Point d)) :
    (⋃ n, trunc A n) = A ∩ {p | origin < p.1} := by
  ext p
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hp
    exact ⟨hn.1,hn.2.1.1⟩
  rintro ⟨ha,hp⟩
  obtain ⟨n,hn⟩ := exists_nat_gt p.1.val
  let m := max n (innerRadius p.2.1)
  exact Set.mem_iUnion.mpr ⟨m,ha,⟨hp,show p.1.val ≤ (m : ℝ) from
    hn.le.trans (Nat.cast_le.mpr (le_max_left _ _))⟩,
    clockInclude d (le_max_right n _) (innerSite p.2.1),
    by rw [latticeSite_include,innerSite_lattice],Set.mem_univ _⟩

theorem trunc_limit (A : Set (Point d)) (P : Measure (Point d))
    (hz : P {p | p.1 = origin} = 0) :
    Tendsto (fun n => P (trunc A n)) atTop (𝓝 (P A)) := by
  have he : P (⋃ n, trunc A n) = P A := by
    rw [trunc_cover]
    refine measure_congr ?_
    filter_upwards [show ∀ᵐ p ∂P, p.1 ≠ origin by simpa [ae_iff] using hz] with p hp
    exact ⟨fun h => h.1,fun h => ⟨h,lt_of_le_of_ne (show origin ≤ p.1 from p.1.property) (Ne.symm hp)⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) (trunc_mono A)
  rwa [he] at ht

theorem intensity_zero (d : ℕ) : intensity d {p | p.1 = origin} = 0 := by
  have he : {p : Point d | p.1 = origin} = ({origin} : Set Span) ×ˢ Set.univ := by
    ext; simp
  have hs : MeasurableEmbedding (Subtype.val : Span → ℝ) := MeasurableEmbedding.subtypeVal measurableSet_Ici
  rw [he,intensity,Measure.prod_prod,hs.comap_apply,Set.image_singleton,Real.volume_singleton,zero_mul]

variable (S : Schedule d J h β) {ω : Space d}

theorem points_zero (hg : S.Good ω) : S.points ω {p | p.1 = origin} = 0 := by
  rw [points,Measure.sum_apply_of_countable,tsum_eq_zero_iff]
  intro k
  rw [Measure.dirac_apply,Set.indicator_of_notMem]
  exact (S.arrival_pos hg.1 hg.2.1 k).ne'

theorem trunc_nat (hg : S.Good ω) (A : Set (Point d)) (n : ℕ) :
    ∃ m : ℕ, S.points ω (trunc A n) = (m : ℝ≥0∞) := by
  classical
  let E := {k | S.pointAt k ω ∈ trunc A n}
  have hf : E.Finite := (S.finite_sites n ω hg.1 origin (horizon n) (horizon n).property).subset
    (fun k hk => ⟨hk.2.1,by obtain ⟨x,hx,_⟩ := hk.2.2; exact ⟨x,hx⟩⟩)
  refine ⟨hf.toFinset.card,?_⟩
  rw [points,Measure.sum_apply_of_countable,tsum_eq_sum (s := hf.toFinset)]
  · have eq : ∑ k ∈ hf.toFinset, Measure.dirac (S.pointAt k ω) (trunc A n) =
        ∑ _k ∈ hf.toFinset, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact Measure.dirac_apply_of_mem (hf.mem_toFinset.mp hk)
    rw [eq]; simp
  intro k hk
  rw [Measure.dirac_apply,Set.indicator_of_notMem]
  exact fun h => hk (hf.mem_toFinset.mpr h)

end Schedule
end ClockGrid
end
end IsingStability.Stopped
