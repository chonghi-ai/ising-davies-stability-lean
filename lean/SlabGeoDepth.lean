import SlabGeoField

/-! # Horizontal neighbours and the centre buffer -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

def slabNbr (i : ↥(slabCore d N n)) : Finset ↥(slabCore d N n) :=
  Finset.univ.filter fun z =>
    z.val ∈ Finset.univ.image (fun p : Fin d × Bool => slabMove i p.1 p.2)

theorem slabNbr_mem (i z : ↥(slabCore d N n)) :
    z ∈ slabNbr i ↔ ∃ j : Fin d, ∃ a : Bool, slabMove i j a = z.val := by
  simp [slabNbr]

theorem slabNbr_card (i : ↥(slabCore d N n)) : (slabNbr i).card ≤ 2*d := by
  let f (p : Fin d × Bool) := slabMove i p.1 p.2
  have hl : (slabNbr i).card ≤ (Finset.univ.image f).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h)
  exact hl.trans (Finset.card_image_le.trans (by simp [Nat.mul_comm]))

def slabDepth (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n)) : ℕ :=
  torusDepth (slabCentre d hN).val i.val

theorem slabDepth_centre (d : ℕ) (hN : 2*n+5 ≤ N) :
    slabDepth hN (slabCentre d hN) = 0 := torusDepth_self _

theorem slabDepth_step (hN : 2*n+5 ≤ N) (i j : ↥(slabCore d N n)) (hj : j ∈ slabNbr i) :
    slabDepth hN j ≤ slabDepth hN i + 1 := by
  obtain ⟨k,a,h⟩ := (slabNbr_mem _ _).mp hj
  apply torusDepth_step
  rw [← h, torusNbr_image (by omega : 3 ≤ N)]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (k.succ,a))

theorem slabDepth_margin (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n))
    (hi : slabDepth hN i < n) (j : Fin d) :
    2 ≤ (i.val j.succ).val ∧ (i.val j.succ).val ≤ 2*n := by
  have hl : coordDist ((slabCentre d hN).val j.succ) (i.val j.succ) < n :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun k =>
      coordDist ((slabCentre d hN).val k) (i.val k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ)) hi
  unfold coordDist coordGap at hl
  rw [slabCentre_coord] at hl
  have h := slabCore_coord i j
  omega

theorem slabMove_inside (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n))
    (hi : slabDepth hN i < n) (j : Fin d) (a : Bool) :
    slabMove i j a ∈ slabCore d N n := by
  rw [slabCore_mem]
  refine ⟨slabMove_zero _ _ _,fun k => ?_⟩
  have h := slabDepth_margin hN i hi k
  rw [slabMove_coord hN]
  split_ifs <;> omega

theorem slabProb_local (J β : ℝ) (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n))
    (hi : slabDepth hN i < n) (x y : Spin ↥(slabCore d N n))
    (he : ∀ j ∈ slabNbr i, x j = y j) :
    frozenProb J (2*J) β (slabCore d N n) (slabSide false) i x =
      frozenProb J (2*J) β (slabCore d N n) (slabSide true) i y := by
  rw [slabProb J β hN,slabProb J β hN]
  refine congrArg (fun s => isingProb β (J * s)) (Finset.sum_congr rfl
    fun j _ => Finset.sum_congr rfl fun a _ => ?_)
  have hx := slabMove_inside hN i hi j a
  rw [slabEntry,slabEntry,dite_eq_left hx,dite_eq_left hx]
  exact congrArg spinSign (he _ ((slabNbr_mem _ _).mpr ⟨j,a,rfl⟩))

end
end IsingStability.Stopped
