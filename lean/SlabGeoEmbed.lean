import SlabGeoDepth

/-! # Centred embeddings of active boxes in different ambient tori -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

def slabShift (hM : 2*m+5 ≤ M) (hn : n ≤ m) (i : ↥(slabCore d N n)) :
    ↥(slabCore d M m) :=
  ⟨Fin.cons ⟨0,by omega⟩ (fun j : Fin d =>
    ⟨(i.val j.succ).val + (m-n),by have h := slabCore_coord i j; omega⟩), by
     rw [slabCore_mem]
     refine ⟨rfl,fun j => ?_⟩
     rw [Fin.cons_succ]
     have h := slabCore_coord i j
     simp only
     omega⟩

theorem slabShift_coord (hM : 2*m+5 ≤ M) (hn : n ≤ m) (i : ↥(slabCore d N n))
    (j : Fin d) : ((slabShift hM hn i).val j.succ).val = (i.val j.succ).val + (m-n) := by
  simp only [slabShift,Fin.cons_succ]

theorem slabCore_ext {i j : ↥(slabCore d N n)}
    (he : ∀ k : Fin d, (i.val k.succ).val = (j.val k.succ).val) : i = j := by
  refine Subtype.ext (funext fun k => Fin.ext ?_)
  cases k using Fin.cases with
  | zero => rw [slabCore_zero,slabCore_zero]
  | succ k => exact he k

def slabEmbed (d : ℕ) (hM : 2*m+5 ≤ M) (hn : n ≤ m) :
    ↥(slabCore d N n) ↪ ↥(slabCore d M m) where
  toFun := slabShift hM hn
  inj' := by
    intro i j hij
    apply slabCore_ext
    intro k
    have h := congrArg (fun z : ↥(slabCore d M m) => (z.val k.succ).val) hij
    simp only [slabShift_coord, Nat.add_right_cancel_iff] at h
    exact h

theorem slabEmbed_coord (hM : 2*m+5 ≤ M) (hn : n ≤ m) (i : ↥(slabCore d N n))
    (j : Fin d) : ((slabEmbed d hM hn i).val j.succ).val = (i.val j.succ).val + (m-n) :=
  slabShift_coord hM hn i j

theorem slabEmbed_centre (d : ℕ) (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M) (hn : n ≤ m) :
    slabEmbed d hM hn (slabCentre d hN) = slabCentre d hM := by
  apply slabCore_ext
  intro k
  rw [slabEmbed_coord,slabCentre_coord,slabCentre_coord]
  omega

theorem slabEmbed_move (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M) (hn : n ≤ m)
    (i : ↥(slabCore d N n)) (j : Fin d) (a : Bool)
    (hi : slabMove i j a ∈ slabCore d N n) :
    slabMove (slabEmbed d hM hn i) j a =
      (slabEmbed d hM hn ⟨slabMove i j a,hi⟩).val := by
  funext k
  apply Fin.ext
  cases k using Fin.cases with
  | zero => rw [slabMove_zero,slabCore_zero]
  | succ k =>
    rw [slabMove_coord hM,slabEmbed_coord,slabEmbed_coord]
    change _ = (slabMove i j a k.succ).val + (m-n)
    rw [slabMove_coord hN]
    have h := slabCore_coord i k
    split_ifs <;> omega

end
end IsingStability.Stopped
