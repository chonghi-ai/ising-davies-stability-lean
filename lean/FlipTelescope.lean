import InteriorSite

/-!
# Single-site paths through the discrepant spins

A duplicate-free list of discrepancies in any order connects the two
labels. Each step costs its own site's oscillation, independently of
the intermediate label.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S : Type} [Fintype C] [Fintype S]

def diffFin (x y : Label C S) : Finset (C ⊕ S) :=
  Finset.univ.filter (fun i => bit i x ≠ bit i y)

theorem mem_diffFin (x y : Label C S) (i : C ⊕ S) :
    i ∈ diffFin x y ↔ bit i x ≠ bit i y := by
  simp only [diffFin, Finset.mem_filter, Finset.mem_univ, true_and]

variable [DecidableEq C] [DecidableEq S]

def flipList (l : List (C ⊕ S)) (x : Label C S) : Label C S :=
  l.foldl (fun z i => flipAt i z) x

omit [Fintype C] [Fintype S] in
theorem flipList_cons (i : C ⊕ S) (l : List (C ⊕ S)) (x : Label C S) :
    flipList (i :: l) x = flipList l (flipAt i x) := rfl

omit [Fintype C] [Fintype S] in
theorem bit_flipList (l : List (C ⊕ S)) (hl : l.Nodup) (x : Label C S) (i : C ⊕ S) :
    bit i (flipList l x) = if i ∈ l then !(bit i x) else bit i x := by
  induction l generalizing x with
  | nil => simp [flipList]
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    rw [flipList_cons, ih hn]
    by_cases he : i = j
    · subst i
      rw [ite_eq_right hj, ite_eq_left List.mem_cons_self]
      exact bit_write j x _
    · have hb : bit i (flipAt j x) = bit i x := by
        change bit i (writeSpin j x (!(bit j x))) = bit i x
        rw [bit, writeSpin_full, Function.update_of_ne he, bit]
      simp only [hb, List.mem_cons, he, false_or]

/-- The endpoint criterion permits any ordering of the discrepancies,
including the empty list when the two labels coincide. -/
theorem flipList_eq_iff (l : List (C ⊕ S)) (hl : l.Nodup) (x y : Label C S) :
    flipList l x = y ↔ l.toFinset = diffFin x y := by
  constructor
  · rintro rfl
    ext i
    rw [List.mem_toFinset, mem_diffFin, bit_flipList l hl]
    by_cases hi : i ∈ l <;> cases bit i x <;> simp [hi]
  · intro he
    apply (splitSpin C S).symm.injective
    funext i
    have h : i ∈ l ↔ bit i x ≠ bit i y := by
      rw [← List.mem_toFinset, he, mem_diffFin]
    change bit i (flipList l x) = bit i y
    rw [bit_flipList l hl]
    simp only [h]
    cases bit i x <;> cases bit i y <;> decide

theorem flipList_diffFin (x y : Label C S) :
    flipList (diffFin x y).toList x = y :=
  (flipList_eq_iff _ (Finset.nodup_toList _) x y).mpr (Finset.toList_toFinset _)

omit [Fintype C] [Fintype S] in
/-- A telescoping estimate along a list in which every site occurs at most once. -/
theorem flipList_bound (f : Label C S → ℂ) (w : C ⊕ S → ℝ)
    (h : ∀ i z, ‖f (flipAt i z) - f z‖ ≤ w i)
    (l : List (C ⊕ S)) (hl : l.Nodup) (x : Label C S) :
    ‖f (flipList l x) - f x‖ ≤ ∑ i ∈ l.toFinset, w i := by
  induction l generalizing x with
  | nil => simp [flipList]
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    have hnot : j ∉ l.toFinset := fun hm => hj (List.mem_toFinset.mp hm)
    rw [flipList_cons, List.toFinset_cons, Finset.sum_insert hnot, add_comm (w j)]
    calc
      _ = ‖(f (flipList l (flipAt j x)) - f (flipAt j x)) +
            (f (flipAt j x) - f x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (ih hn _) (h j x))

/-- The scalar estimate used for a fixed exterior block in equation (4.10). -/
theorem flip_telescope (f : Label C S → ℂ) (w : C ⊕ S → ℝ)
    (h : ∀ i z, ‖f (flipAt i z) - f z‖ ≤ w i) (x y : Label C S) :
    ‖f x - f y‖ ≤ ∑ i ∈ diffFin x y, w i := by
  have ht := flipList_bound f w h (diffFin x y).toList (Finset.nodup_toList _) x
  rw [flipList_diffFin, Finset.toList_toFinset, norm_sub_rev] at ht
  exact ht

end
end IsingStability.Stopped
