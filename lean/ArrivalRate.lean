import EventPoisson
import AuditClockFull

/-! # A quadratic bound for two or more rings in a finite window -/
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

def sizeAt (R : ℕ) (t : Seed) (x : Span) : ℕ := (S.cube R t x).1.1

theorem size_add (R : ℕ) (t : Seed) {a b : Span} (hab : a ≤ b) :
    S.sizeAt R t a + (S.rings R a b t).1 = S.sizeAt R t b := by
  have h := S.offset_add R t hab
  have he := congrArg (fun f : SiteOffsets d R => ∑ x, f x) h
  simpa only [Pi.add_apply,Finset.sum_add_distrib,sizeAt,offset,clockProfile_sum] using he

theorem size_mono (R : ℕ) (t : Seed) : Monotone (S.sizeAt R t) := by
  intro a b hab
  rw [← S.size_add R t hab]
  exact Nat.le_add_right _ _

def loadRate (d R : ℕ) (a b : Span) :=
  (Fintype.card (ClockCube d R) : ℝ) * (b.val-a.val)

theorem single_total (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a ≤ b) (n : ℕ) :
    MeasurableSet {t | (S.rings R a b t).1 = n} ∧
    seedLaw {t | (S.rings R a b t).1 = n} =
      ENNReal.ofReal (poissonWeight (loadRate d R a b) n) := by
  have hs : Separated (fun _ : Unit => a) (fun _ => b) Finset.univ :=
    fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim
  simpa [loadRate] using S.total_poisson hd (fun _ => R) Finset.univ (fun _ _ => hab) hs (fun _ => n)

theorem two_bound (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a ≤ b) :
    seedLaw {t | 2 ≤ (S.rings R a b t).1} ≤ ENNReal.ofReal ((loadRate d R a b)^2) := by
  let v := loadRate d R a b
  have h0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)
  let E (i : ℕ) := {t | (S.rings R a b t).1 = i}
  have he : {t | 2 ≤ (S.rings R a b t).1} = (E 0 ∪ E 1)ᶜ := by
    ext t
    change 2 ≤ _ ↔ ¬((S.rings R a b t).1 = 0 ∨ (S.rings R a b t).1 = 1)
    omega
  obtain ⟨hm0,hz⟩ := S.single_total hd R hab 0
  obtain ⟨hm1,hu⟩ := S.single_total hd R hab 1
  have hdj : Disjoint (E 0) (E 1) := Set.disjoint_left.mpr fun _ he hf =>
    Nat.zero_ne_one (Eq.trans (Eq.symm he) hf)
  rw [he,prob_compl_eq_one_sub (hm0.union hm1),measure_union hdj hm1,hz,hu]
  apply tsub_le_iff_right.mpr
  rw [← ENNReal.ofReal_add (poisson_weight_nonneg v h0 _) (poisson_weight_nonneg v h0 _),
    ← ENNReal.ofReal_add (sq_nonneg v)
      (add_nonneg (poisson_weight_nonneg v h0 _) (poisson_weight_nonneg v h0 _))]
  apply ENNReal.one_le_ofReal.mpr
  change 1 ≤ v^2 + (poissonWeight v 0 + poissonWeight v 1)
  simp only [poissonWeight,Nat.factorial_zero,Nat.factorial_one,pow_zero,pow_one,Nat.cast_one,
    div_one,mul_one]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (show 0 ≤ 1+v by linarith)]
def skipped (R : ℕ) (a b : Span) : Set Seed :=
  {t | ∃ n, S.sizeAt R t a < n ∧ n < S.sizeAt R t b ∧ ∀ x, S.sizeAt R t x ≠ n}

theorem skipped_half (hd : 0 < d) (R : ℕ) (k : ℕ) {a b : Span} (hab : a ≤ b) :
    seedLaw (S.skipped R a b) ≤ ENNReal.ofReal ((loadRate d R a b)^2 * (1/2)^k) := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero,mul_one]
    refine (measure_mono ?_).trans (S.two_bound hd R hab)
    rintro t ⟨n,h₁,h₂,_⟩
    change 2 ≤ (S.rings R a b t).1
    have := S.size_add R t hab
    omega
  | succ k ih =>
    let c : Span := ⟨(a.val+b.val)/2,div_nonneg (add_nonneg a.property b.property) (by norm_num)⟩
    have hab' : a.val ≤ b.val := hab
    have hac : a ≤ c := show a.val ≤ (a.val+b.val)/2 by linarith
    have hcb : c ≤ b := show (a.val+b.val)/2 ≤ b.val by linarith
    have sub : S.skipped R a b ⊆ S.skipped R a c ∪ S.skipped R c b := by
      rintro t ⟨n,h₁,h₂,h₃⟩
      rcases (h₃ c).lt_or_gt with lt|gt
      · exact Or.inr ⟨n,lt,h₂,h₃⟩
      · exact Or.inl ⟨n,h₁,gt,h₃⟩
    refine (measure_mono sub).trans ((measure_union_le _ _).trans
      ((add_le_add (ih hac) (ih hcb)).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    simp only [loadRate,c]
    ring

theorem skipped_null (hd : 0 < d) (R : ℕ) {a b : Span} (hab : a ≤ b) :
    seedLaw (S.skipped R a b) = 0 := by
  have ht := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((loadRate d R a b)^2))
  rw [mul_zero,ENNReal.ofReal_zero] at ht
  exact le_bot_iff.mp (ge_of_tendsto ht (Eventually.of_forall fun k => S.skipped_half hd R k hab))

def horizon (n : ℕ) : Span := ⟨n,Nat.cast_nonneg _⟩

def Ordinary (t : Seed) : Prop :=
  ∀ R, (S.cube R t origin).1 = clockEmpty _ ∧
    ∀ b n, n ≤ S.sizeAt R t b → ∃ a, S.sizeAt R t a = n

theorem ordinary_ae (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∀ᵐ t ∂seedLaw, S.Ordinary t := by
  have he := ae_all_iff.mpr (fun R => (S.heat_law hd hJ hb).empty_prefix R)
  have hn (R m : ℕ) : ∀ᵐ t ∂seedLaw, t ∉ S.skipped R origin (horizon m) :=
    ae_iff.mpr (by simpa using S.skipped_null hd R (show origin ≤ horizon m from (horizon m).property))
  filter_upwards [he,ae_all_iff.mpr fun R => ae_all_iff.mpr (hn R)] with t ht hh
  intro R
  refine ⟨ht R,fun b n h => ?_⟩
  have hz : S.sizeAt R t origin = 0 := by rw [sizeAt,ht R]; rfl
  by_contra! hc
  obtain ⟨m,hm⟩ := exists_nat_gt b.val
  have h₁ := h.trans (S.size_mono R t (show b ≤ horizon m from hm.le))
  exact hh R m ⟨n,lt_of_le_of_ne (by omega) (hc origin), lt_of_le_of_ne h₁ (hc _).symm,hc⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped


