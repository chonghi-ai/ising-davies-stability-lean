import ProjectClockSlice

/-!
# Exact finite-length thinning

For a given target of length k, choosing its positions among n rings
leaves one unrestricted omitted-site sum per remaining position.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {A B : Type} (s : Finset ℝ)

def recordAtom (a b : ClockRecord A s) : ℝ := if b = a then 1 else 0

theorem recordAtom_empty (a : ClockRecord A s) (i : A) (m : ↥s) :
    recordAtom s (clockEmpty s) (clockAppend s a i m) = 0 := by
  refine ite_eq_right ?_
  intro h
  exact Nat.succ_ne_zero a.1 (congrArg Sigma.fst h)

variable [Fintype A] [Fintype B] (e : A ↪ B)

theorem recordAtom_append (a b : ClockRecord A s) (i : A) (m : ↥s) :
    (∑ j : A, ∑ v : ↥s, Midpoint.mass s v.val *
      recordAtom s (clockAppend s a i m) (clockAppend s b j v)) =
      Midpoint.mass s m.val * recordAtom s a b := by
  simp only [recordAtom,clockAppend_eq]
  by_cases he : b = a
  · subst b
    simp [ite_and]
  · simp [he]

theorem clockSlice_empty (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (n : ℕ) :
    clockSlice s n (recordAtom s (clockEmpty s) ∘ clockClip s e) = clockOmitted A B ^ n := by
  induction n with
  | zero =>
    simp only [clockSlice,Fintype.sum_unique,cellProduct,Fin.prod_univ_zero,one_mul,pow_zero]
    change recordAtom s (clockEmpty s : ClockRecord A s) (clockEmpty s) = 1
    simp [recordAtom]
  | succ n ih =>
    rw [clockSlice_clip s e hs h1, ih, pow_succ']
    simp [clockSlice,recordAtom_empty]

theorem clockSlice_append (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (n : ℕ) (a : ClockRecord A s) (i : A) (m : ↥s) :
    clockSlice s (n+1) (recordAtom s (clockAppend s a i m) ∘ clockClip s e) =
      clockOmitted A B * clockSlice s n (recordAtom s (clockAppend s a i m) ∘ clockClip s e) +
      Midpoint.mass s m.val * clockSlice s n (recordAtom s a ∘ clockClip s e) := by
  rw [clockSlice_clip s e hs h1]
  simp only [recordAtom_append,clockSlice,Function.comp_apply,Finset.mul_sum,
    mul_left_comm (Midpoint.mass s m.val)]

theorem clockSlice_atom (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (n k : ℕ) (u : Fin k → A) (m : Fin k → ↥s) :
    clockSlice s n (recordAtom s ⟨k,u,m⟩ ∘ clockClip s e) =
      (n.choose k : ℝ) * clockOmitted A B ^ (n-k) * cellProduct s m := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have he : (⟨0,u,m⟩ : ClockRecord A s) = clockEmpty s := by
        rw [show u = Fin.elim0 from Subsingleton.elim _ _,show m = Fin.elim0 from Subsingleton.elim _ _]
        rfl
      rw [he,clockSlice_empty s e hs h1]
      simp [cellProduct]
    | succ k =>
      simp only [clockSlice,Fintype.sum_unique,Nat.choose_zero_succ,Nat.cast_zero,zero_mul]
      have hn : (clockEmpty s : ClockRecord A s) ≠ ⟨k+1,u,m⟩ :=
        fun h => Nat.succ_ne_zero k (congrArg Sigma.fst h.symm)
      change _ * recordAtom s ⟨k+1,u,m⟩ (clockEmpty s) = 0
      rw [recordAtom,ite_eq_right hn,mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have he : (⟨0,u,m⟩ : ClockRecord A s) = clockEmpty s := by
        rw [show u = Fin.elim0 from Subsingleton.elim _ _,show m = Fin.elim0 from Subsingleton.elim _ _]
        rfl
      rw [he,clockSlice_empty s e hs h1]
      simp [cellProduct]
    | succ k =>
      obtain ⟨⟨i,u⟩,rfl⟩ := (Fin.snocEquiv (n := k) (fun _ => A)).surjective u
      obtain ⟨⟨v,m⟩,rfl⟩ := (Fin.snocEquiv (n := k) (fun _ => ↥s)).surjective m
      change clockSlice s (n+1) (recordAtom s (clockAppend s ⟨k,u,m⟩ i v) ∘ clockClip s e) =
        _ * _ * cellProduct s (Fin.snoc m v)
      rw [clockSlice_append s e hs h1, ih, ih, cellProduct_snoc,
        Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right]
      by_cases h : k+1 ≤ n
      · rw [show n-k = n-(k+1)+1 by omega,pow_succ]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),Nat.cast_zero]
        ring

end
end IsingStability.Stopped

