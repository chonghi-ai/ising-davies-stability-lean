import CommonBlock

/-!
# Nonzero blocks and exact conservation in a surviving update

The argument permits splitting by a common flow and collisions after a
marked write. A nonzero output needs at least one actual contributing
input. No normalization, positivity or uniqueness of the input is assumed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {I C S W : Type} [Fintype I] [Fintype C] [Fintype S] [Fintype W]

def flowAtLabel (D : (I → Block W) →ₗ[ℝ] (I → Block W)) (t : ℝ) (z : I) :
    (I → Block W) →ₗ[ℝ] Block W where
  toFun y := blockFlow D t y z
  map_add' x y := congrFun (blockFlow_map_add D t x y) z
  map_smul' r y := congrFun (blockFlow_map_smul D t r y) z

theorem blockFlow_contributor (D : (I → Block W) →ₗ[ℝ] (I → Block W)) (t : ℝ)
    (y : I → Block W) (z : I) (hz : blockFlow D t y z ≠ 0) :
    ∃ x, y x ≠ 0 ∧ blockFlow D t (atom x (y x)) z ≠ 0 := by
  change flowAtLabel D t z y ≠ 0 at hz
  rw [← sum_atom y, map_sum] at hz
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine ⟨x, ?_, hx⟩
  intro h
  exact hx (by rw [h, map_zero, map_zero])

variable (D : (S → Block W) →ₗ[ℝ] (S → Block W)) (t : ℝ) (ht : 0 ≤ t)
    (y : Good C S → Block W) (z : Good C S)

include ht in
/-- One input contributes a nonzero matrix to z and has the same two cores. -/
theorem commonBlock_contributor (hz : blockFlow (liftCore (C × C) D) t y z ≠ 0) :
    ∃ x, y x ≠ 0 ∧ x.1 = z.1 ∧
      blockFlow (liftCore (C × C) D) t (atom x (y x)) z ≠ 0 := by
  obtain ⟨x,hx,hxz⟩ := blockFlow_contributor _ _ _ _ hz
  refine ⟨x,hx,?_,hxz⟩
  by_contra h
  have h0 : (fun u => atom x (y x) (z.1,u)) = 0 := by
    funext u
    have hn : x ≠ (z.1,u) := fun he => h (show x.1 = (z.1,u).1 from congrArg Prod.fst he)
    simp [atom_apply, hn]
  apply hxz
  rw [show blockFlow _ _ _ z =
    blockFlow D t (fun u => atom x (y x) (z.1,u)) z.2 from
      blockFlow_liftCore D t ht (atom x (y x)) z.1 z.2, h0]
  exact map_zero (flowAtLabel D t z.2)

include ht in
theorem commonBlock_witness (hz : blockFlow (liftCore (C × C) D) t y z ≠ 0) :
    ∃ x, y x ≠ 0 ∧ x.1 = z.1 := by
  obtain ⟨x,hx,hc,_⟩ := commonBlock_contributor D t ht y z hz
  exact ⟨x,hx,hc⟩

section Mark
variable (p : C × S → ℝ) (put : C × S → Bool → C × S) (u : ℝ)
    (v : Good C S → Block W) (j : Good C S)

omit [Fintype W] in
theorem markedGain_witness (hz : markedGain p put u v j ≠ 0) :
    ∃ x, v x ≠ 0 ∧ markedPair p put u x = incl j := by
  classical
  change push (markedPair p put u) v (incl j) ≠ 0 at hz
  rw [push_apply] at hz
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  by_cases he : markedPair p put u x = incl j
  · exact ⟨x,by simpa only [ite_eq_left he] using hx,he⟩
  · exact (hx (ite_eq_right he)).elim

/-- If no nonzero column is deleted, collisions preserve total complex trace. -/
theorem markedGain_trace_eq
    (h : ∀ x, v x ≠ 0 → (markedPair p put u x).1.2 = (markedPair p put u x).2.2) :
    (∑ i, matrixTrace W (markedGain p put u v i)) = ∑ i, matrixTrace W (v i) := by
  rw [← total_apply, ← total_apply, ← sum_atom v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : v x = 0
  · simp only [hx, map_zero]
  let a := markedPair p put u x
  have ha : a.1.2 = a.2.2 := h x hx
  let b : Good C S := ((a.1.1,a.2.1),a.1.2)
  have he : markedPair p put u x = incl b := by
    change a = ((a.1.1,a.1.2),(a.2.1,a.1.2))
    exact Prod.ext rfl (Prod.ext rfl ha.symm)
  rw [markedGain_atom_good p put u x b he, total_atom, total_atom]

end Mark
end
end IsingStability.Stopped
