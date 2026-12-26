import ProjectClockClip

/-! # Recurrence for a projected word of a fixed ambient length -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} (s : Finset ℝ)

theorem cellProduct_snoc {n : ℕ} (a : Fin n → ↥s) (m : ↥s) :
    cellProduct s (Fin.snoc a m) = cellProduct s a * Midpoint.mass s m.val := by
  simp only [cellProduct,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]

variable [Fintype A] [Fintype B] (e : A ↪ B)

def clockOmitted (A B : Type) [Fintype A] [Fintype B] : ℝ :=
  (Fintype.card B : ℝ) - Fintype.card A

theorem clockSite_sum (F : Option A → ℝ) :
    (∑ i : B, F (clockSite e (some i))) =
      clockOmitted A B * F none + ∑ i, F (some i) := by
  have he : (∑ i, (F (some i) - F none)) =
      ∑ i : B, (F (clockSite e (some i)) - F none) := by
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp [clockSite,Function.extend_apply' _ _ _ hi]
    · intro i
      rw [clockSite_hit]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  unfold clockOmitted
  linarith only [he]

def clockSlice (n : ℕ) (F : ClockRecord B s → ℝ) : ℝ :=
  ∑ u : Fin n → B, ∑ m : Fin n → ↥s, cellProduct s m * F ⟨n,u,m⟩

theorem clockSlice_succ (n : ℕ) (F : ClockRecord B s → ℝ) :
    clockSlice s (n+1) F =
      clockSlice s n (fun a => ∑ i : B, ∑ m : ↥s,
        Midpoint.mass s m.val * F (clockAppend s a i m)) := by
  unfold clockSlice
  rw [← (Fin.snocEquiv (n := n) (fun _ => B)).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro u
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i => ∑ m : ↥s,
    cellProduct s a * (Midpoint.mass s m.val * F (clockAppend s ⟨n,u,a⟩ i m)))]
  apply Fintype.sum_congr
  intro i
  rw [← (Fin.snocEquiv (n := n) (fun _ => ↥s)).sum_comp, Fintype.sum_prod_type,Finset.sum_comm]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro m
  change cellProduct s (Fin.snoc a m) * F (clockAppend s ⟨n,u,a⟩ i m) = _
  rw [cellProduct_snoc,mul_assoc]

theorem clockSlice_clip (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (n : ℕ) (F : ClockRecord A s → ℝ) :
    clockSlice s (n+1) (F ∘ clockClip s e) =
      clockOmitted A B * clockSlice s n (F ∘ clockClip s e) +
      clockSlice s n (fun a => ∑ i : A, ∑ m : ↥s, Midpoint.mass s m.val *
        F (clockAppend s (clockClip s e a) i m)) := by
  rw [clockSlice_succ]
  simp only [clockSlice,Function.comp_apply,clockClip_append,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro u
  apply Fintype.sum_congr
  intro a
  let z := clockClip s e ⟨n,u,a⟩
  have he := clockSite_sum e (fun i => ∑ m : ↥s, Midpoint.mass s m.val * F (clockPush s z i m))
  have hz : (∑ m : ↥s, Midpoint.mass s m.val * F (clockPush s z none m)) = F z := by
    change (∑ m : ↥s, Midpoint.mass s m.val * F z) = _
    rw [← Finset.sum_mul, Finset.sum_coe_sort s (Midpoint.mass s),Midpoint.mass_total s hs h1,one_mul]
  rw [hz] at he
  simpa only [Finset.mul_sum,mul_add,mul_left_comm (cellProduct s a) (clockOmitted A B),
    z,clockPush] using congrArg (fun v => cellProduct s a * v) he

end
end IsingStability.Stopped

