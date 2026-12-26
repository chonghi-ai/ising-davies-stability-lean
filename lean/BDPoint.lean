import OddSite
import FrozenGibbs

/-! # Uniform cylinder and point masses for every frozen exterior -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Classical
variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def frozenPinned (x : Spin ↥I) (s : Finset ↥I) (y : Spin ↥I) : ℝ :=
  if ∀ j ∈ s, y j = x j then frozenGibbs J h β I τ y else 0

theorem frozenRate_complement (hl : 3 ≤ L) (i : ↥I) (y : Spin ↥I) :
    frozenRate J h β I τ i (fullFlip i y) = 1 - frozenRate J h β I τ i y := by
  rw [frozenRate, frozenRate, frozenPatch_flip,torusLoss_eq_energy_diff hl,
    torusLoss_eq_energy_diff hl,fullFlip_involutive,← isingRate_neg,neg_sub]

theorem frozenGibbs_pair (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (i : ↥I) (y : Spin ↥I) :
    rateFloor d J h β * (frozenGibbs J h β I τ y + frozenGibbs J h β I τ (fullFlip i y)) ≤
      frozenGibbs J h β I τ y := by
  have hu := frozenRate_balance J h β I τ hl i y
  have hf : rateFloor d J h β ≤ frozenRate J h β I τ i (fullFlip i y) :=
    torus_rate_floor J h β hl hJ hb i.val _
  refine (mul_le_mul_of_nonneg_right hf
    (add_nonneg (frozenGibbs_nonneg _ _ _ _ _ _) (frozenGibbs_nonneg _ _ _ _ _ _))).trans ?_
  rw [mul_add,mul_comm _ (frozenGibbs _ _ _ _ _ (fullFlip i y)),← hu,frozenRate_complement J h β I τ hl]
  exact le_of_eq (by ring)

set_option maxHeartbeats 500000 in
theorem frozenPinned_extend (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Spin ↥I)
    (s : Finset ↥I) (i : ↥I) (hi : i ∉ s) :
    rateFloor d J h β * (∑ y, frozenPinned J h β I τ x s y) ≤
      ∑ y, frozenPinned J h β I τ x (insert i s) y := by
  let a := frozenPinned J h β I τ x s
  let b := frozenPinned J h β I τ x (insert i s)
  have hp (y : Spin ↥I) : rateFloor d J h β * (a y + a (fullFlip i y)) ≤
      b y + b (fullFlip i y) := by
    have hs : (∀ j ∈ s, fullFlip i y j = x j) ↔ ∀ j ∈ s, y j = x j := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [fullFlip,hji]
    by_cases hh : ∀ j ∈ s, y j = x j
    · have hc := frozenGibbs_pair J h β I τ hl hJ hb i
      simp only [a,b,frozenPinned,Finset.forall_mem_insert,hs,iff_true_intro hh, and_true,↓reduceIte]
      have hf : fullFlip i y i = !(y i) := Function.update_self _ _ _
      by_cases hy : y i = x i
      · have hn : fullFlip i y i ≠ x i := by rw [hf,hy]; cases x i <;> decide
        rw [ite_eq_left hy,ite_eq_right hn,add_zero]
        exact hc y
      · have he : fullFlip i y i = x i := by rw [hf]; revert hy; cases y i <;> cases x i <;> decide
        rw [ite_eq_right hy, ite_eq_left he, zero_add,add_comm]
        have hlower := hc (fullFlip i y)
        rw [fullFlip_involutive i y] at hlower
        exact hlower
    simp only [a,b,frozenPinned,Finset.forall_mem_insert,hs,iff_false_intro hh,and_false,↓reduceIte,
      add_zero,mul_zero,le_refl]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_add_distrib,
    (fullFlip i).sum_comp a,(fullFlip i).sum_comp b] at hu
  change rateFloor d J h β * (∑ y, a y) ≤ ∑ y, b y
  linarith only [hu]

theorem frozenPinned_floor (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Spin ↥I) (s : Finset ↥I) :
    rateFloor d J h β ^ s.card ≤ ∑ y, frozenPinned J h β I τ x s y := by
  induction s using Finset.induction_on with
  | empty => simp [frozenPinned,frozenGibbs_sum]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (rateFloor_pos _ _ _ _).le).trans
      (frozenPinned_extend J h β I τ hl hJ hb x s i hi)

theorem frozenGibbs_floor (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (x : Spin ↥I) :
    rateFloor d J h β ^ I.card ≤ frozenGibbs J h β I τ x := by
  have hu := frozenPinned_floor J h β I τ hl hJ hb x Finset.univ
  rw [Finset.card_univ,Fintype.card_coe,
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (fun y _ hne => ?_)] at hu
  · simpa [frozenPinned] using hu
  · exact ite_eq_right (fun h => hne (funext fun j => h j (Finset.mem_univ _)))

end
end IsingStability.Stopped

