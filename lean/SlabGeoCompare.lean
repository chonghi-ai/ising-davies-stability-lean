import SlabGeoEmbed

/-! # Comparison of plus-side fields under centred inclusion -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

theorem slabEntry_compare (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M) (hn : n ≤ m)
    (i : ↥(slabCore d N n)) (x : Spin ↥(slabCore d N n)) (y : Spin ↥(slabCore d M m))
    (hxy : ∀ j, y (slabEmbed d hM hn j) ≤ x j) (k : Fin d) (a : Bool) :
    slabEntry true y (slabEmbed d hM hn i) k a ≤ slabEntry true x i k a := by
  by_cases h : slabMove i k a ∈ slabCore d N n
  · have he := slabEmbed_move hN hM hn i k a h
    unfold slabEntry
    rw [dite_eq_left h]
    have hj : slabMove (slabEmbed d hM hn i) k a ∈ slabCore d M m :=
      he.symm ▸ (slabEmbed d hM hn ⟨slabMove i k a,h⟩).property
    rw [dite_eq_left hj]
    exact (congrArg y (Subtype.ext he)).le.trans (hxy ⟨slabMove i k a,h⟩)
  · simp [slabEntry,h]

theorem slabProb_compare (J β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M) (hn : n ≤ m)
    (i : ↥(slabCore d N n)) (x : Spin ↥(slabCore d N n)) (y : Spin ↥(slabCore d M m))
    (hxy : ∀ j, y (slabEmbed d hM hn j) ≤ x j) :
    frozenProb J (2*J) β (slabCore d M m) (slabSide true) (slabEmbed d hM hn i) y ≤
      frozenProb J (2*J) β (slabCore d N n) (slabSide true) i x := by
  rw [slabProb J β hN,slabProb J β hM]
  exact isingProb_mono hb (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun a _ => spinSign_mono
      (slabEntry_compare hN hM hn i x y hxy k a)) hJ)

end
end IsingStability.Stopped
