import Ghost27Half

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

def rooted (x : Spin (slabBox d N)) : Spin (Vertex d N)
  | none => true
  | some i => x (embed d N i)

theorem step_tests (i : ↥(cube d N)) (j : Fin d) (a : Bool) :
    phaseMove i.val (j,a) ∈ cube d N ↔
      if a then (embed d N i j).val+1 < 2*N+1 else (embed d N i j).val ≠ 0 := by
  have hi := embed_val i j
  rw [cube_mem]
  constructor
  · intro h
    have hj := abs_le.mp (h j)
    simp only [phaseMove,Function.update_self] at hj
    split_ifs at hj ⊢ <;> omega
  intro h k
  by_cases hk : k = j
  · subst k
    rw [abs_le]
    simp only [phaseMove,Function.update_self]
    split_ifs at h ⊢ <;> omega
  simpa only [phaseMove,Function.update_of_ne hk] using ((cube_mem i.val).mp i.property k)

theorem step_embed (i : ↥(cube d N)) (j : Fin d) (a : Bool)
    (h : phaseMove i.val (j,a) ∈ cube d N) (v : Fin (2*N+1))
    (hv : (v.val : ℤ) = (embed d N i j).val + (if a then (1 : ℤ) else -1)) :
    embed d N ⟨phaseMove i.val (j,a),h⟩ = Function.update (embed d N i) j v := by
  funext k
  apply Fin.ext
  have hi := embed_val i k
  have he := embed_val ⟨phaseMove i.val (j,a),h⟩ k
  by_cases hk : k = j
  · subst k
    rw [Function.update_self]
    simp only [phaseMove,Function.update_self] at he ⊢
    omega
  rw [Function.update_of_ne hk]
  simp only [phaseMove,Function.update_of_ne hk] at he ⊢
  omega

theorem rooted_entry (x : Spin (slabBox d N)) (i : ↥(cube d N)) (j : Fin d) (a : Bool) :
    rooted x (q0 (i,j,a)) = slabBoxEntry true x (embed d N i) j a := by
  by_cases h : phaseMove i.val (j,a) ∈ cube d N
  · rw [q0,dite_eq_left h,rooted]
    have hm := (step_tests i j a).mp h
    cases a <;> simp only [slabBoxEntry,Bool.false_eq_true,↓reduceIte] at hm ⊢
    · rw [ite_eq_right hm]
      exact congrArg x (step_embed i j false h _ (by simp only [Bool.false_eq_true,↓reduceIte];omega))
    · rw [dite_eq_left hm]
      exact congrArg x (step_embed i j true h _ (by simp))
  · rw [q0,dite_eq_right h,rooted]
    have hm := mt (step_tests i j a).mpr h
    cases a <;> simp only [slabBoxEntry,Bool.false_eq_true,↓reduceIte,not_not] at hm ⊢
    · rw [ite_eq_left hm]
    · rw [dite_eq_right hm]

end Susc.Free.SL
end
end IsingStability.Stopped
