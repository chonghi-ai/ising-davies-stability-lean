import ClockConcatWord

/-! # Poisson word convolution with all marked letters retained -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem orderedClock_convolution (A : Type) [Fintype A] (t u : ℝ) (n : ℕ) :
    (∑ i : Fin (n+1), orderedClockMass A t i.val * orderedClockMass A u (n-i.val)) =
      orderedClockMass A (t+u) n := by
  have hh : Real.exp (-(Fintype.card A * (t+u))) =
      Real.exp (-(Fintype.card A*t))*Real.exp (-(Fintype.card A*u)) := by
    rw [← Real.exp_add]
    ring_nf
  unfold orderedClockMass
  rw [hh, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,Finset.sum_div]
  apply Fintype.sum_congr
  intro i
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have he : (n.choose i.val:ℝ) * i.val.factorial * (n-i.val).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp
  rw [← he]
  ring

variable {A B : Type} [Fintype A] [Fintype B] (s : Finset ℝ)

def clockRecordWeight (t : ℝ) (a : ClockRecord A s) : ℝ :=
  orderedClockMass A t a.1 * cellProduct s a.2.2

theorem clockRecordWeight_nonneg (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) (a : ClockRecord A s) : 0 ≤ clockRecordWeight s t a := by
  unfold clockRecordWeight orderedClockMass cellProduct
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ =>
    Midpoint.mass_nonneg _ (hs _ (a.2.2 j).property).1)

theorem clockRecordWeight_one (A : Type) [Fintype A] [Nonempty A]
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (clockRecordWeight (A := A) s t) 1 := by
  rw [sum_finite_fibers _ (clockRecordWeight_nonneg s hs ht)]
  simpa only [Fintype.sum_prod_type,clockRecordWeight] using clockEncode_normalized s A hs h1 t

theorem clockCut_convolution (t u : ℝ) (a : ClockRecord A s) :
    (∑ i : Fin (a.1+1), clockRecordWeight s t (clockSliceAt s a i).1 *
      clockRecordWeight s u (clockSliceAt s a i).2) = clockRecordWeight s (t+u) a := by
  unfold clockRecordWeight
  rw [← orderedClock_convolution, Finset.sum_mul]
  apply Fintype.sum_congr
  intro i
  have hm := cellProduct_concat s (clockSliceAt s a i).1 (clockSliceAt s a i).2
  rw [clockSliceAt_concat] at hm
  rw [hm, mul_mul_mul_comm]
  rfl

theorem clockConcat_push (t u : ℝ) :
    pushMass (fun z : ClockRecord A s × ClockRecord A s => clockConcat s z.1 z.2)
      (fun z => clockRecordWeight s t z.1 * clockRecordWeight s u z.2) =
    clockRecordWeight s (t+u) := by
  funext a
  rw [pushMass, ← (clockCutEquiv s a).tsum_eq, tsum_fintype]
  exact clockCut_convolution s t u a

theorem clockRecordWeight_clip (e : A ↪ B) (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    pushMass (clockClip s e) (clockRecordWeight s t) = clockRecordWeight s t := by
  classical
  funext a
  have h := clockClip_mass s e hs h1 t a
  let f (b : ClockRecord B s) := clockRecordWeight s t b *
    (if clockClip s e b = a then (1:ℝ) else 0)
  have hf : HasSum f (clockRecordWeight s t a) := by
    rw [sum_finite_fibers f (fun b => mul_nonneg (clockRecordWeight_nonneg s hs ht b)
      (by split <;> norm_num))]
    apply h.congr_fun
    intro n
    simp only [Fintype.sum_prod_type,f,clockRecordWeight,clockSlice,Finset.mul_sum,
      Function.comp_apply,recordAtom, mul_assoc]
  exact
    (hasSum_subtype_iff_indicator (s := {b | clockClip s e b = a})
      (f := clockRecordWeight s t)).mpr (hf.congr_fun (fun b => by simp [Set.indicator, f])) |>.tsum_eq

end
end IsingStability.Stopped
