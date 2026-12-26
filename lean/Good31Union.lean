import HeatOrder
import ComparisonLaw

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

variable {d L : ℕ} {J h β : ℝ}

def cost {B : Type} [Fintype B] (e : B → TorusSite d L) (c : ℝ) : Spin (TorusSite d L) → ℝ :=
  (c/2) • ∑ i, spinObs (e i)

theorem cost_le {B : Type} [Fintype B] (e : B → TorusSite d L) {c : ℝ} (hc : 0 ≤ c)
    (f : Spin (TorusSite d L) → ℝ) (hb : ∀ x y, f y - f x ≤ c)
    (he : ∀ x y, (∀ i, x (e i) = y (e i)) → f y = f x)
    (x y : Spin (TorusSite d L)) (hxy : x ≤ y) :
    f y - f x ≤ cost e c y - cost e c x := by
  simp only [cost,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← mul_sub,← Finset.sum_sub_distrib]
  have hn (i : B) : 0 ≤ spinObs (e i) y - spinObs (e i) x :=
    sub_nonneg.mpr (spinSign_mono (hxy _))
  by_cases hh : ∀ i, x (e i) = y (e i)
  · rw [he _ _ hh,sub_self]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => hn i))
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have hs := ordered_spin_indicator hxy (e i)
  rw [ite_eq_left (Ne.symm hi)] at hs
  refine (hb _ _).trans ?_
  have hk := Finset.single_le_sum (f := fun j => spinObs (e j) y - spinObs (e j) x)
    (fun j _ => hn j) (Finset.mem_univ i)
  exact (show c ≤ c/2 * (spinObs (e i) y - spinObs (e i) x) by
    rw [show spinObs (e i) y - spinObs (e i) x = 2 by linarith]; linarith).trans
      (mul_le_mul_of_nonneg_left hk (by positivity))

theorem union {B : Type} [Fintype B] (e : B → TorusSite d L) {c : ℝ} (hc : 0 ≤ c)
    (f : Spin (TorusSite d L) → ℝ) (hbound : ∀ x y, f y - f x ≤ c)
    (he : ∀ x y, (∀ i, x (e i) = y (e i)) → f y = f x)
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    (evolveAt (heatQ (torusProb J h β)) t f (fun _ => true) -
      evolveAt (heatQ (torusProb J h β)) t f (fun _ => false))/2 ≤
    (Fintype.card B:ℝ) * c * uTorus d L hl J h β t / 2 := by
  have hq := heat_compare_tests _ (torusProb_mem J h β) (torusProb_mono J h β hJ hb)
    t ht f (cost e c) (fun _ => true) (fun _ => false) (fun _ => true) (fun _ => false)
    (fun R hR => cost_le e hc f hbound he _ _ (hR (fun _ => Bool.false_le true)))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply hq.trans
  have hw (i : B) : evolveAt (heatQ (torusProb J h β)) t (spinObs (e i)) (fun _ => true) -
      evolveAt (heatQ (torusProb J h β)) t (spinObs (e i)) (fun _ => false) =
      2*uTorus d L hl J h β t := by
    rw [uTorus_eq hl J h β t (e i),heatGap]
    ring
  simp only [cost,evolveAt,map_smul,map_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    ← mul_sub, ← Finset.sum_sub_distrib]
  unfold evolveAt at hw
  simp only [hw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end IsingStability.Stopped.Good
