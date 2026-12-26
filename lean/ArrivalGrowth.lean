import ArrivalRate

/-! # Every site rings without bound, with no exceptional site -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I]

namespace Schedule
variable (S : Schedule d J h β)

def quiet (J h β : ℝ) (x : ClockCube d R) : ℝ≥0∞ :=
  ENNReal.ofReal (pushMass (fun w : Record d J h β R => profile w x)
    (clockRecordWeight _ 1) 0)

include S in
theorem quiet_lt (hd : 0 < d) (x : ClockCube d R) : quiet J h β x < 1 := by
  let A := {t | profile (S.rings R origin (horizon 1) t) x = 0}
  let B := {t | profile (S.rings R origin (horizon 1) t) = fun _ => 1}
  have h01 : origin ≤ horizon 1 := (horizon 1).property
  have eq : seedLaw A = quiet J h β x := by
    simpa [A,quiet,horizon,origin] using (S.segment_map hd R h01 (fun w => profile w x) 0).2
  have hp := S.segment_map hd R h01 profile (fun _ => 1)
  have hb : 0 < seedLaw B := by
    unfold B
    rw [hp.2,profile_weight _ (clockBins_bounds d J h β) (heatThresholds_one _)]
    apply ENNReal.ofReal_pos.mpr
    apply Finset.prod_pos
    intro i _
    simp [poissonWeight,horizon,origin]
    positivity
  have hdj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro t ht hu
    exact Nat.zero_ne_one ((Eq.symm ht).trans (congrFun hu x))
  rw [← eq]
  have hv : seedLaw (A ∪ B) ≤ 1 := prob_le_one
  rw [measure_union hdj hp.1] at hv
  exact (ENNReal.lt_add_right (measure_ne_top _ _) hb.ne').trans_le hv

theorem grows (hd : 0 < d) (x : ClockCube d R) (m : ℕ) :
    ∀ᵐ t ∂seedLaw, ∃ i, S.offset R t (horizon m) x < S.offset R t (horizon i) x := by
  let a (i : ℕ) := horizon (m+i)
  let b (i : ℕ) := horizon (m+i+1)
  have hab (i) : a i ≤ b i := by
    change ((m+i : ℕ) : ℝ) ≤ ((m+i+1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ _
  have hs (n) : Separated a b (Finset.range n) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun t hi hj => ?_
    have hl (i j : ℕ) (hij : i < j) : b i ≤ a j := by
      change ((m+i+1 : ℕ) : ℝ) ≤ ((m+j : ℕ) : ℝ)
      exact_mod_cast (show m+i+1 ≤ m+j by omega)
    rcases lt_or_gt_of_ne hij with h|h
    · exact hj.1.not_ge (hi.2.trans (hl i j h))
    · exact hi.1.not_ge (hj.2.trans (hl j i h))
  rw [ae_iff]
  apply le_bot_iff.mp
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (S.quiet_lt hd x))
  apply Eventually.of_forall
  intro n
  have h := (S.mixed_law hd (fun _ => R) (Finset.range n) (fun i _ => hab i) (hs n)
    (fun _ w => profile w x) (fun _ => 0)).2
  have dt (i) : (b i).val - (a i).val = 1 := by simp [a,b,horizon]
  simp only [dt,Finset.prod_const,Finset.card_range] at h
  unfold quiet
  rw [← h]
  apply measure_mono
  intro t ht i _
  have he := congrFun (S.offset_add R t (hab i)) x
  simp only [Pi.add_apply] at he
  have hm := S.offset_le t (show horizon m ≤ a i from
    show (m:ℝ) ≤ ↑(m+i) from Nat.cast_le.mpr (Nat.le_add_right m i)) x x rfl
  have hn : S.offset R t (b i) x ≤ S.offset R t (horizon m) x :=
    le_of_not_gt (fun hh => ht ⟨_,hh⟩)
  change clockProfile (S.rings R (a i) (b i) t).2.1 x = 0
  omega

def Recurrent (t : Seed) : Prop := ∀ R (x : ClockCube d R) n, ∃ i, n < S.offset R t (horizon i) x

theorem recurrent_ae (hd : 0 < d) : ∀ᵐ t ∂seedLaw, S.Recurrent t := by
  filter_upwards [ae_all_iff.mpr fun R => ae_all_iff.mpr fun x : ClockCube d R =>
    ae_all_iff.mpr (S.grows hd x)] with t ht
  intro R x n
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := ht R x 0
    exact ⟨i,lt_of_le_of_lt (Nat.zero_le _) hi⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨i,hi⟩ := ht R x m
    exact ⟨i,lt_of_le_of_lt hm hi⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped



