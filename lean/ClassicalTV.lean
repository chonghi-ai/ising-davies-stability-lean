import ClassicalMarkov

/-!
# Classical variant of Theorem 5.2

The row norm is twice total variation. Adding a time interval averages
the rows. Subtracting the stationary row before averaging also gives
the product estimate. Thus a quarter in total variation gives a half
in the row norm. The floor bound starts at one full interval.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

theorem classical_tv_weighted (t C : ℝ)
    (hb : ∀ x : Spin (TorusSite d L), 2 * classicalTV J h β t x ≤ C)
    (w : Spin (TorusSite d L) → ℝ) :
    (∑ y, |∑ z, w z * (classicalKernel J h β t z y - gibbsProb J h β y)|) ≤
      (∑ z, |w z|) * C := by
  refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [abs_mul, ← Finset.mul_sum]
  have hz := hb z
  rw [classicalTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hz
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem classical_tv_mono (s t C : ℝ) (hs : 0 ≤ s)
    (hb : ∀ x : Spin (TorusSite d L), 2 * classicalTV J h β t x ≤ C)
    (x : Spin (TorusSite d L)) :
    2 * classicalTV J h β (s+t) x ≤ C := by
  have he (y : Spin (TorusSite d L)) :
      classicalKernel J h β (s+t) x y - gibbsProb J h β y =
        ∑ z, classicalKernel J h β s x z * (classicalKernel J h β t z y - gibbsProb J h β y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, classical_kernel_add,
      classical_kernel_sum, one_mul]
  have hw := classical_tv_weighted J h β t C hb (classicalKernel J h β s x)
  simp only [abs_of_nonneg (classical_kernel_nonneg J h β s hs x _),
    classical_kernel_sum, one_mul] at hw
  rw [classicalTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  simp only [he]
  exact hw

theorem classical_tv_product (hl : 3 ≤ L) (s t C : ℝ) (ht : 0 ≤ t)
    (hb : ∀ x : Spin (TorusSite d L), 2 * classicalTV J h β t x ≤ C)
    (x : Spin (TorusSite d L)) :
    2 * classicalTV J h β (s+t) x ≤ 2 * classicalTV J h β s x * C := by
  have he (y : Spin (TorusSite d L)) :
      classicalKernel J h β (s+t) x y - gibbsProb J h β y =
        ∑ z, (classicalKernel J h β s x z - gibbsProb J h β z) *
          (classicalKernel J h β t z y - gibbsProb J h β y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sub_mul, classical_kernel_sum, gibbsProb_sum, classical_kernel_add,
      classical_gibbs_at J h β hl t ht, one_mul]
    ring
  simp only [classicalTV, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), he]
  exact classical_tv_weighted J h β t C hb
    (fun z => classicalKernel J h β s x z - gibbsProb J h β z)

theorem uTorus_le_twice_tv (d L : ℕ) (hl : 3 ≤ L) (J h β t C : ℝ)
    (hb : ∀ x : Spin (TorusSite d L), 2 * classicalTV J h β t x ≤ C) :
    uTorus d L hl J h β t ≤ C := by
  let i : TorusSite d L := fun _ => ⟨0,by omega⟩
  have hf : ∀ x, |spinObs i x| ≤ 1 := by
    intro x
    simp only [spinObs, spinSign]
    split <;> norm_num
  have ht (x : Spin (TorusSite d L)) := (classical_tv_test J h β t (spinObs i) 1 hf x).trans
    ((mul_one _).le.trans (hb x))
  have hplus := (abs_le.mp (ht (fun _ => true))).2
  have hminus := (abs_le.mp (ht (fun _ => false))).1
  change heatGap (torusProb J h β) t i ≤ C
  unfold heatGap
  linarith only [hplus,hminus]

theorem classical_time_pos (d L : ℕ) (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    0 < classicalTime d L J h β (1/4) := by
  obtain ⟨ht,hb⟩ := classical_time_attained (d := d) J h β hl hJ hβ (1/4) (by norm_num)
  refine ht.lt_of_ne fun hzero => ?_
  rw [← hzero] at hb
  have hq := uTorus_le_twice_tv d L hl J h β 0 (1/2) (fun x => by linarith only [hb x])
  rw [uTorus_zero] at hq
  norm_num at hq

variable (hl : 3 ≤ L) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (T : ℝ) (hT : 0 < T)
    (hb : classicalTime d L J h β (1/4) ≤ T)

include hl hJ hβ hT hb in
theorem classical_tv_floor (t : ℝ) (ht : T ≤ t) (x : Spin (TorusSite d L)) :
    2 * classicalTV J h β t x ≤ (1/2:ℝ)^⌊t/T⌋₊ := by
  let τ := classicalTime d L J h β (1/4)
  have hq := (classical_time_attained (d := d) J h β hl hJ hβ (1/4) (by norm_num)).2
  have hh (y : Spin (TorusSite d L)) : 2 * classicalTV J h β T y ≤ 1/2 := by
    have he := classical_tv_mono J h β (T-τ) τ (1/2) (sub_nonneg.mpr hb)
      (fun z => by dsimp [τ]; linarith only [hq z]) y
    rwa [sub_add_cancel] at he
  have hs (n : ℕ) (y : Spin (TorusSite d L)) :
      2 * classicalTV J h β (((n+1 : ℕ) : ℝ)*T) y ≤ (1/2:ℝ)^(n+1) := by
    induction n with
    | zero => simpa only [zero_add,Nat.cast_one,one_mul,pow_one] using hh y
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      exact (classical_tv_product J h β hl _ T _ hT.le hh y).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hu := (step_remainder T hT t (hT.le.trans ht)).1
  have hn : 1 ≤ ⌊t/T⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hT).mpr ht)
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [he] at hu ⊢
  have hq' := classical_tv_mono J h β _ _ _ hu (hs n) x
  rwa [sub_add_cancel] at hq'

theorem classical_time_decay {d L : ℕ} (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (T : ℝ) (hT : 0 < T) (hb : classicalTime d L J h β (1/4) ≤ T)
    (t : ℝ) (ht : T ≤ t) : uTorus d L hl J h β t ≤ (1/2:ℝ)^⌊t/T⌋₊ :=
  uTorus_le_twice_tv d L hl J h β t _ (classical_tv_floor J h β hl hJ hβ T hT hb t ht)

end
end IsingStability.Stopped
