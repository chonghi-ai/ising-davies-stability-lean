import Plus27Site

/-! # Translation of an intrinsic plus box to an arbitrary interior site -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d n m : ℕ} (v : slabBox d m)
    (hv : ∀ j, n ≤ (v j).val ∧ (v j).val+n ≤ 2*m)

def translateBox : slabBox d n ↪ slabBox d m where
  toFun i j := ⟨(v j).val-n+(i j).val,by have := hv j; omega⟩
  inj' := by
    intro i k h
    funext j
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val (congrFun h j))

theorem translateBox_val (i : slabBox d n) (j : Fin d) :
    ((translateBox v hv i) j).val = (v j).val-n+(i j).val := rfl

theorem translateBox_centre : translateBox v hv (slabBoxCentre d n) = v := by
  funext j
  apply Fin.ext
  rw [translateBox_val]
  exact Nat.sub_add_cancel (hv j).1

theorem translateBox_update (i : slabBox d n) (j : Fin d)
    (k : Fin (2*n+1)) (l : Fin (2*m+1))
    (h : (v j).val-n+k.val = l.val) :
    translateBox v hv (Function.update i j k) =
      Function.update (translateBox v hv i) j l := by
  funext a
  apply Fin.ext
  by_cases ha : a = j
  · subst a
    rwa [translateBox_val,Function.update_self,Function.update_self]
  rw [translateBox_val,Function.update_of_ne ha,Function.update_of_ne ha,translateBox_val]

theorem translateBox_entry (i : slabBox d n) (x : Spin (slabBox d n)) (y : Spin (slabBox d m))
    (hxy : ∀ j, y (translateBox v hv j) ≤ x j) (j : Fin d) (a : Bool) :
    slabBoxEntry true y (translateBox v hv i) j a ≤ slabBoxEntry true x i j a := by
  have he := translateBox_val v hv i j
  have ht := hv j
  cases a <;> simp only [slabBoxEntry,Bool.false_eq_true,↓reduceIte]
  · by_cases h : (i j).val = 0
    · rw [ite_eq_left h]
      exact Bool.le_true _
    rw [ite_eq_right h,ite_eq_right (show (translateBox v hv i j).val ≠ 0 by omega)]
    rw [← translateBox_update v hv i j ⟨(i j).val-1,by omega⟩ _ (by simp only; omega)]
    exact hxy _
  · by_cases h : (i j).val + 1 < 2*n+1
    · rw [dite_eq_left h,dite_eq_left (show (translateBox v hv i j).val+1 < 2*m+1 by omega)]
      rw [← translateBox_update v hv i j ⟨(i j).val+1,h⟩ _ (by simp only; omega)]
      exact hxy _
    rw [dite_eq_right h]
    exact Bool.le_true _

theorem translateBox_prob {J β : ℝ} (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (i : slabBox d n) (x : Spin (slabBox d n)) (y : Spin (slabBox d m))
    (hxy : ∀ j, y (translateBox v hv j) ≤ x j) :
    slabBoxProb J β true (translateBox v hv i) y ≤ slabBoxProb J β true i x :=
  isingProb_mono hb (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun a _ => spinSign_mono
      (translateBox_entry v hv i x y hxy j a)) hJ)

end Susc.Free.SL
end
end IsingStability.Stopped
