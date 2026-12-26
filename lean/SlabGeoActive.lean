import SlabGeoDefs

/-! # Exact active set of a three-layer slab -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

theorem slabMove_mem (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n)) (j : Fin d) (b : Bool) :
    slabMove i j b ∈ slabArea d N n := by
  rw [slabArea_mem,slabMove_zero]
  refine ⟨Or.inl (by omega),fun k => ?_⟩
  have h := slabCore_coord i k
  rw [slabMove_coord hN]
  split_ifs <;> omega

theorem slabVertical_move (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n)) (b : Bool) :
    ((torusMove i.val (0,b)) 0).val = if b then 1 else N-1 := by
  simp only [torusMove,Function.update_self,coordMove]
  have h := slabCore_zero i
  split_ifs <;> first | rfl | (simp only; omega) | omega

theorem slabVertical_mem (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n)) (b : Bool) :
    torusMove i.val (0,b) ∈ slabArea d N n := by
  rw [slabArea_mem,slabVertical_move hN]
  refine ⟨by split <;> omega,fun j => ?_⟩
  simpa only [torusMove,Function.update_of_ne j.succ_ne_zero]
    using (slabCore_coord i j).2.trans (Nat.le_succ _)

theorem slabActive (d : ℕ) (hN : 2*n+5 ≤ N) :
    activeSites (slabArea d N n) = slabCore d N n := by
  ext x
  rw [mem_activeSites]
  constructor
  · intro hx
    have hu := (slabArea_mem x).mp (hx (Finset.mem_insert_self _ _))
    have hall (j : Fin (d+1)) (b : Bool) := (slabArea_mem _).mp (hx
      (Finset.mem_insert_of_mem (show torusMove x (j,b) ∈ torusNbr x by
        rw [torusNbr_image (by omega : 3 ≤ N)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    rw [slabCore_mem]
    constructor
    · have hp := (hall 0 true).1
      have hm := (hall 0 false).1
      have h0 := hu.1
      simp only [torusMove,Function.update_self,coordMove,Bool.false_eq_true,↓reduceIte] at hp hm
      split_ifs at hp hm <;> simp only at hp hm <;> omega
    · intro j
      have hp := (hall j.succ true).2 j
      have hm := (hall j.succ false).2 j
      have h0 := hu.2 j
      simp only [torusMove,Function.update_self,coordMove,Bool.false_eq_true,↓reduceIte] at hp hm
      split_ifs at hp hm <;> simp only at hp hm <;> omega
  · intro hx y hy
    let i : ↥(slabCore d N n) := ⟨x,hx⟩
    rcases Finset.mem_insert.mp hy with rfl|h
    · rw [slabArea_mem]
      exact ⟨Or.inl ((slabCore_zero i).le.trans (Nat.zero_le _)),
        fun j => (slabCore_coord i j).2.trans (Nat.le_succ _)⟩
    rw [torusNbr_image (by omega : 3 ≤ N)] at h
    obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    cases j using Fin.cases with
    | zero => exact slabVertical_mem hN i b
    | succ j => exact slabMove_mem hN i j b

end
end IsingStability.Stopped
