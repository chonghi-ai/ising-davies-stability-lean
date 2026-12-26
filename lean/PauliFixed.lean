import PauliTrace

/-!
# Fixed points of the two Pauli conjugations

Invariance under all support Z conjugations eliminates off-diagonal
entries in each spectator sector. The X conjugations force all remaining
entries in that sector to agree.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem fullFlip_constant (f : Spin V → ℂ) (hf : ∀ i σ, f (fullFlip i σ) = f σ)
    (σ τ : Spin V) : f σ = f τ := by
  suffices h : ∀ s : Finset V, ∀ a : Spin V, (∀ i ∉ s, a i = τ i) → f a = f τ from
    h Finset.univ σ (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [show a = τ from funext fun i => ha i (Finset.notMem_empty _)]
  | @insert i s _ ih =>
    intro a ha
    have he : f (Function.update a i (τ i)) = f a := by
      by_cases h : a i = τ i
      · rw [← h, Function.update_eq_self]
      · have h' : τ i = !(a i) := by revert h; cases a i <;> cases τ i <;> simp
        rw [h']
        exact hf i a
    rw [← he]
    apply ih
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · rw [Function.update_of_ne hji]
      exact ha j (by simp [hji, hj])

variable (P : V → Prop) [DecidablePred P] (O : Block (Spin V))
    (fix : ∀ i, P i → ∀ z, spinAd i z O = O)

include fix in
theorem spinAd_fixed_sector (s t : Spin {i // ¬ P i}) :
    exteriorSector s t (relabelBlock (supportSplit P) O) =
      sectorMean P O s t • (1 : Block (Spin {i // P i})) := by
  let D := exteriorSector s t (relabelBlock (supportSplit P) O)
  have hd (a b : Spin {i // P i}) : D a a = D b b := by
    refine fullFlip_constant (fun x => D x x) ?_ a b
    intro i x
    have h := congrArg
      (fun M : Block (Spin V) => M ((supportSplit P).symm (s,x)) ((supportSplit P).symm (t,x)))
      (fix i.val i.property false)
    rw [spinAd_X_apply, split_flip_inside_symm P i.val i.property,
      split_flip_inside_symm P i.val i.property] at h
    exact h
  ext a b
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, smul_eq_mul, mul_one, sectorMean, matrixTrace_apply]
    change D a a = _ * ∑ x, D x x
    rw [Finset.sum_congr rfl (show ∀ x ∈ Finset.univ, D x x = D a a from fun x _ => hd x a),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := Spin {i // P i}))), one_mul]
  · rw [ite_eq_right hab, smul_zero]
    obtain ⟨i,hne⟩ := Function.ne_iff.mp hab
    let x := (supportSplit P).symm (s,a)
    let y := (supportSplit P).symm (t,b)
    have hxy : x i.val ≠ y i.val := by
      change (supportSplit P x).2 i ≠ (supportSplit P y).2 i
      simp [x, y, hne]
    have h := congrArg (fun M : Block (Spin V) => M x y) (fix i.val i.property true)
    rw [spinAd_Z_apply, ite_eq_right hxy] at h
    exact neg_eq_self.mp h

include fix in
theorem spinAd_fixed_average : pauliAverage P O = O := by
  apply (relabelBlock (supportSplit P)).injective
  ext ⟨s,a⟩ ⟨t,b⟩
  exact congrArg (fun M : Block (Spin {i // P i}) => M a b)
    ((pauliAverage_sector P O s t).trans (spinAd_fixed_sector P O fix s t).symm)

end
end IsingStability.Stopped
