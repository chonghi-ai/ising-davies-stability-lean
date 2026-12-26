import FrozenBoundary

/-! # Centred thin slabs, frozen sides and the active layer -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

/-- The vertical coordinate is the first one. Horizontal coordinates run from
zero to twice the radius plus two, including an exterior layer on each side. -/
def slabArea (d N n : ℕ) : Finset (TorusSite (d+1) N) :=
  Finset.univ.filter fun x =>
    ((x 0).val ≤ 1 ∨ (x 0).val + 1 = N) ∧ ∀ j : Fin d, (x j.succ).val ≤ 2*n+2

def slabCore (d N n : ℕ) : Finset (TorusSite (d+1) N) :=
  Finset.univ.filter fun x =>
    (x 0).val = 0 ∧ ∀ j : Fin d, 1 ≤ (x j.succ).val ∧ (x j.succ).val ≤ 2*n+1

theorem slabArea_mem (x : TorusSite (d+1) N) :
    x ∈ slabArea d N n ↔ ((x 0).val ≤ 1 ∨ (x 0).val + 1 = N) ∧
      ∀ j : Fin d, (x j.succ).val ≤ 2*n+2 := by
  simp only [slabArea,Finset.mem_filter,Finset.mem_univ,true_and]

theorem slabCore_mem (x : TorusSite (d+1) N) :
    x ∈ slabCore d N n ↔ (x 0).val = 0 ∧
      ∀ j : Fin d, 1 ≤ (x j.succ).val ∧ (x j.succ).val ≤ 2*n+1 := by
  simp only [slabCore,Finset.mem_filter,Finset.mem_univ,true_and]

theorem slabCore_zero (i : ↥(slabCore d N n)) : (i.val 0).val = 0 :=
  ((slabCore_mem _).mp i.property).1

theorem slabCore_coord (i : ↥(slabCore d N n)) (j : Fin d) :
    1 ≤ (i.val j.succ).val ∧ (i.val j.succ).val ≤ 2*n+1 :=
  ((slabCore_mem _).mp i.property).2 j

def slabCentre (d : ℕ) (hN : 2*n+5 ≤ N) : ↥(slabCore d N n) :=
  ⟨Fin.cons ⟨0,by omega⟩ (fun _ => ⟨n+1,by omega⟩), by
    rw [slabCore_mem]
    simp only [Fin.cons_zero,Fin.cons_succ,true_and]
    intro j
    omega⟩

theorem slabCentre_coord (hN : 2*n+5 ≤ N) (j : Fin d) :
    ((slabCentre d hN).val j.succ).val = n+1 := by
  simp [slabCentre]

/-- Vertical faces are always minus. Only the side on the middle hyperplane changes. -/
def slabSide (b : Bool) : Spin (TorusSite (d+1) N) :=
  fun x => if (x 0).val = 0 then b else false

theorem slabSide_minus (d N : ℕ) :
    (slabSide false : Spin (TorusSite (d+1) N)) = fun _ => false := by
  funext x
  simp [slabSide]

def slabMove (i : ↥(slabCore d N n)) (j : Fin d) (b : Bool) : TorusSite (d+1) N :=
  torusMove i.val (j.succ,b)

theorem slabMove_zero (i : ↥(slabCore d N n)) (j : Fin d) (b : Bool) :
    (slabMove i j b 0).val = 0 := by
  simpa [slabMove,torusMove,Function.update_of_ne (Ne.symm j.succ_ne_zero)] using slabCore_zero i

theorem slabMove_coord (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n))
    (j : Fin d) (b : Bool) (k : Fin d) :
    (slabMove i j b k.succ).val =
      if k = j then (if b then (i.val k.succ).val + 1 else (i.val k.succ).val - 1)
      else (i.val k.succ).val := by
  have hp := slabCore_coord i k
  by_cases h : k = j
  · subst j
    simp only [slabMove,torusMove,Function.update_self,ite_true,coordMove]
    split_ifs <;> first | rfl | omega
  simp [slabMove,torusMove,h]

end
end IsingStability.Stopped
