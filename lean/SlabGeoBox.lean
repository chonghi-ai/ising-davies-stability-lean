import SlabGeoCard

/-! # Intrinsic zero-field Ising box with both side conditions -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

/-- A horizontal step that leaves the intrinsic box reads the prescribed side spin.
No periodic coordinate operation enters this definition. -/
def slabBoxEntry (b : Bool) (x : Spin (slabBox d n)) (i : slabBox d n)
    (j : Fin d) (a : Bool) : Bool :=
  if a then
    if h : (i j).val + 1 < 2*n+1 then x (Function.update i j ⟨(i j).val+1,h⟩) else b
  else
    if (i j).val = 0 then b else x (Function.update i j ⟨(i j).val-1,by omega⟩)

def slabBoxField (J : ℝ) (b : Bool) (i : slabBox d n) (x : Spin (slabBox d n)) : ℝ :=
  J * ∑ j : Fin d, ∑ a : Bool, spinSign (slabBoxEntry b x i j a)

def slabBoxProb (J β : ℝ) (b : Bool) (i : slabBox d n) (x : Spin (slabBox d n)) : ℝ :=
  isingProb β (slabBoxField J b i x)

theorem slabBoxMove_inside (hN : 2*n+5 ≤ N) (i : slabBox d n)
    (j : Fin d) (a : Bool) (z : Fin (2*n+1))
    (hz : z.val + 1 = if a then (i j).val + 2 else (i j).val) :
    slabMove (slabBoxEquiv d hN i) j a =
      (slabBoxEquiv d hN (Function.update i j z)).val := by
  funext k
  apply Fin.ext
  cases k using Fin.cases with
  | zero => rw [slabMove_zero,slabCore_zero]
  | succ k =>
    rw [slabMove_coord hN,slabBoxEquiv_coord,slabBoxEquiv_coord]
    by_cases he : k = j
    · subst k
      rw [Function.update_self]
      simp only [ite_true]
      split_ifs at hz ⊢ <;> omega
    rw [Function.update_of_ne he,ite_eq_right he]

theorem slabEntry_inside (hN : 2*n+5 ≤ N) (b : Bool) (i : slabBox d n)
    (x : Spin ↥(slabCore d N n)) (j : Fin d) (a : Bool) (z : Fin (2*n+1))
    (hz : z.val + 1 = if a then (i j).val + 2 else (i j).val) :
    slabEntry b x (slabBoxEquiv d hN i) j a =
      x (slabBoxEquiv d hN (Function.update i j z)) := by
  have he := slabBoxMove_inside hN i j a z hz
  have hm : slabMove (slabBoxEquiv d hN i) j a ∈ slabCore d N n :=
    he.symm ▸ (slabBoxEquiv d hN (Function.update i j z)).property
  rw [slabEntry,dite_eq_left hm]
  exact congrArg x (Subtype.ext he)

theorem slabEntry_outside (hN : 2*n+5 ≤ N) (b : Bool) (i : slabBox d n)
    (x : Spin ↥(slabCore d N n)) (j : Fin d) (a : Bool)
    (hz : if a then 2*n+1 ≤ (i j).val+1 else (i j).val = 0) :
    slabEntry b x (slabBoxEquiv d hN i) j a = b := by
  have hm : slabMove (slabBoxEquiv d hN i) j a ∉ slabCore d N n := by
    intro h
    have he := ((slabCore_mem _).mp h).2 j
    rw [slabMove_coord hN,slabBoxEquiv_coord] at he
    split_ifs at hz he <;> omega
  rw [slabEntry,dite_eq_right hm]

theorem slabBoxEntry_eq (hN : 2*n+5 ≤ N) (b : Bool) (i : slabBox d n)
    (x : Spin ↥(slabCore d N n)) (j : Fin d) (a : Bool) :
    slabEntry b x (slabBoxEquiv d hN i) j a =
      slabBoxEntry b (x ∘ slabBoxEquiv d hN) i j a := by
  unfold slabBoxEntry
  cases a <;> simp only [Bool.false_eq_true,↓reduceIte,Function.comp_apply]
  · split
    · exact slabEntry_outside hN b i x j false (by simp only [Bool.false_eq_true,↓reduceIte]; assumption)
    · apply slabEntry_inside
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
  · split
    · apply slabEntry_inside
      rfl
    · apply slabEntry_outside
      simp only [ite_true]
      omega

end
end IsingStability.Stopped
