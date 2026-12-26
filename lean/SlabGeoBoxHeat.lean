import SlabGeoBox

/-! # Conjugacy of the slab generator with the intrinsic Ising box generator -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

theorem slabBoxField_eq (J : ℝ) (hN : 2*n+5 ≤ N) (b : Bool) (i : slabBox d n)
    (x : Spin ↥(slabCore d N n)) :
    graphField torusNbr J (2*J) (slabBoxEquiv d hN i).val
      (supportPatch (fun k => k ∈ slabCore d N n) (slabSide b) x) =
      slabBoxField J b i (x ∘ slabBoxEquiv d hN) := by
  rw [slabField J hN]
  simp only [slabBoxField,slabBoxEntry_eq hN]

theorem slabBoxProb_eq (J β : ℝ) (hN : 2*n+5 ≤ N) (b : Bool) (i : slabBox d n)
    (x : Spin ↥(slabCore d N n)) :
    frozenProb J (2*J) β (slabCore d N n) (slabSide b) (slabBoxEquiv d hN i) x =
      slabBoxProb J β b i (x ∘ slabBoxEquiv d hN) := by
  rw [frozenProb,torusProb,slabBoxField_eq J hN,slabBoxProb]

theorem slabBox_heatQ (J β : ℝ) (hN : 2*n+5 ≤ N) (b : Bool)
    (f : Spin (slabBox d n) → ℝ) (x : Spin ↥(slabCore d N n)) :
    heatQ (frozenProb J (2*J) β (slabCore d N n) (slabSide b))
      (fun y => f (y ∘ slabBoxEquiv d hN)) x =
    heatQ (slabBoxProb J β b) f (x ∘ slabBoxEquiv d hN) := by
  rw [heatQ_apply,heatQ_apply]
  symm
  refine Fintype.sum_equiv (slabBoxEquiv d hN) _ _ fun i => ?_
  rw [slabBoxProb_eq J β hN]
  simp only [Function.update_comp_eq_of_injective x (slabBoxEquiv d hN).injective]

theorem slabBoxProb_mem (J β : ℝ) (b : Bool) (i : slabBox d n) (x : Spin (slabBox d n)) :
    slabBoxProb J β b i x ∈ Set.Icc (0:ℝ) 1 := isingProb_mem _ _

end
end IsingStability.Stopped
