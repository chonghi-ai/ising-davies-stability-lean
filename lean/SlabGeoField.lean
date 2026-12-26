import SlabGeoActive

/-! # Exact cancellation of the vertical pair and the applied field -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

def slabEntry (b : Bool) (x : Spin ↥(slabCore d N n)) (i : ↥(slabCore d N n))
    (j : Fin d) (a : Bool) : Bool :=
  if h : slabMove i j a ∈ slabCore d N n then x ⟨slabMove i j a,h⟩ else b

theorem slabEntry_eq (b : Bool) (x : Spin ↥(slabCore d N n)) (i : ↥(slabCore d N n))
    (j : Fin d) (a : Bool) :
    supportPatch (fun k => k ∈ slabCore d N n) (slabSide b) x (slabMove i j a) =
      slabEntry b x i j a := by
  unfold slabEntry
  split
  · exact supportPatch_pos _ _ _ _ _
  · rw [supportPatch_neg _ _ _ _ (by assumption)]
    simp [slabSide,slabMove_zero]

theorem slabVertical_eq (hN : 2*n+5 ≤ N) (b : Bool) (x : Spin ↥(slabCore d N n))
    (i : ↥(slabCore d N n)) (a : Bool) :
    supportPatch (fun k => k ∈ slabCore d N n) (slabSide b) x
      (torusMove i.val (0,a)) = false := by
  have hv : (torusMove i.val (0,a) 0).val ≠ 0 := by
    rw [slabVertical_move hN]
    split <;> omega
  have hn : torusMove i.val (0,a) ∉ slabCore d N n := fun h =>
    hv ((slabCore_mem _).mp h).1
  rw [supportPatch_neg _ _ _ _ hn]
  simp [slabSide,hv]

theorem slabField (J : ℝ) (hN : 2*n+5 ≤ N) (b : Bool) (i : ↥(slabCore d N n))
    (x : Spin ↥(slabCore d N n)) :
    graphField torusNbr J (2*J) i.val
      (supportPatch (fun k => k ∈ slabCore d N n) (slabSide b) x) =
    J * ∑ j : Fin d, ∑ a : Bool, spinSign (slabEntry b x i j a) := by
  have hl : 3 ≤ N := by omega
  rw [graphField,torusNbr_image hl,Finset.sum_image (torusMove_inj hl _).injOn,
    Fintype.sum_prod_type,Fin.sum_univ_succ]
  have he := slabEntry_eq b x i
  unfold slabMove at he
  simp only [slabVertical_eq hN,he]
  rw [show (∑ _a : Bool, spinSign false) = -2 by simp [spinSign]]
  ring

theorem slabProb (J β : ℝ) (hN : 2*n+5 ≤ N) (b : Bool) (i : ↥(slabCore d N n))
    (x : Spin ↥(slabCore d N n)) :
    frozenProb J (2*J) β (slabCore d N n) (slabSide b) i x =
      isingProb β (J * ∑ j : Fin d, ∑ a : Bool, spinSign (slabEntry b x i j a)) := by
  rw [frozenProb,torusProb,slabField J hN]

theorem slabProb_flip (J β : ℝ) (hN : 2*n+5 ≤ N) (i : ↥(slabCore d N n))
    (x : Spin ↥(slabCore d N n)) :
    frozenProb J (2*J) β (slabCore d N n) (slabSide false) i (fun j => !(x j)) =
      1 - frozenProb J (2*J) β (slabCore d N n) (slabSide true) i x := by
  have hs (j : Fin d) (a : Bool) :
      spinSign (slabEntry false (fun z => !(x z)) i j a) =
        -spinSign (slabEntry true x i j a) := by
    unfold slabEntry
    split
    · rename_i h
      have hn (v : Bool) : spinSign (!v) = -spinSign v := by cases v <;> simp [spinSign]
      exact hn (x ⟨slabMove i j a,h⟩)
    · simp [spinSign]
  rw [slabProb J β hN,slabProb J β hN]
  simp only [hs,Finset.sum_neg_distrib,mul_neg,isingProb,isingRate_neg]

end
end IsingStability.Stopped
