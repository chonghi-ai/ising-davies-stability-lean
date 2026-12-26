import FieldBallMetric

/-! # A diagonal face without indexing lattice paths

Only neighbours with signed-coordinate sum R are changed. From an active
vertex the face can be reached precisely by the two positive coordinate
steps if its signed-coordinate sum is R-1, and by no steps otherwise.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d L R : ℕ}

variable (o : TorusSite d L) (a b : Fin d) (hab : a ≠ b)

def fieldFaceLevel (x : TorusSite d L) : ℤ :=
  signedCoord (o a) (x a) + signedCoord (o b) (x b)

include hab in
theorem fieldFaceLevel_le (x : TorusSite d L) :
    fieldFaceLevel o a b x ≤ (torusDepth o x : ℤ) := by
  have h : (∑ i ∈ ({a,b} : Finset (Fin d)), coordDist (o i) (x i)) ≤ torusDepth o x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  simp only [Finset.sum_insert (show a ∉ ({b} : Finset _) by simp [hab]),Finset.sum_singleton] at h
  have ha := signedCoord_abs (o a) (x a)
  have hb := signedCoord_abs (o b) (x b)
  unfold fieldFaceLevel
  omega

include hab in
theorem fieldFaceLevel_step (hl : 2*R+3 ≤ L) (x : TorusSite d L) (hx : torusDepth o x ≤ R)
    (j : Fin d) (s : Bool) :
    fieldFaceLevel o a b (torusMove x (j,s)) =
      fieldFaceLevel o a b x + (if j = a ∨ j = b then if s then 1 else -1 else 0) := by
  have h := signedCoord_ball_move (o j) (x j) hl (signedCoord_bound o x hx j) s
  by_cases hj : j = a
  · subst j
    simp only [fieldFaceLevel,torusMove,Function.update_self,Function.update_of_ne (Ne.symm hab),
      h,true_or,↓reduceIte]
    ring
  by_cases hk : j = b
  · subst j
    simp only [fieldFaceLevel,torusMove,Function.update_self,Function.update_of_ne hab,
      h,or_true,↓reduceIte]
    ring
  simp [fieldFaceLevel,torusMove,hj,hk,Ne.symm hj,Ne.symm hk]

theorem fieldBall_step_mem (hl : 3 ≤ L) (x : TorusSite d L) (j : Fin d) :
    torusMove x (j,true) ∈ torusNbr x := by
  rw [torusNbr_image hl]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (j,true))

include hab in
theorem fieldFace_reached (hl : 2*R+3 ≤ L) :
    ∃ x ∈ geoBall o R, fieldFaceLevel o a b x = R := by
  induction R with
  | zero =>
    refine ⟨o,(mem_geoBall o o 0).mpr (torusDepth_self o).le,?_⟩
    simp [fieldFaceLevel,signedCoord]
    split_ifs <;> omega
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih (by omega)
    have h := (mem_geoBall o x n).mp hx
    refine ⟨torusMove x (a,true),(mem_geoBall _ _ _).mpr ?_,?_⟩
    · exact (torusDepth_step o x _ (fieldBall_step_mem (by omega) x a)).trans (Nat.succ_le_succ h)
    · rw [fieldFaceLevel_step o a b hab (R:=n) (by omega) x h, he]
      simp

include hab in
theorem fieldFace_neighbors (hd : 0 < d) (hl : 2*R+3 ≤ L) (x : TorusSite d L)
    (hx : torusDepth o x < R) :
    ((torusNbr x \ activeSites (geoBall o R)).filter
      fun y => fieldFaceLevel o a b y = R) =
    if fieldFaceLevel o a b x + 1 = R then
      {torusMove x (a,true),torusMove x (b,true)} else ∅ := by
  have hL : 3 ≤ L := by omega
  have hb := fieldFaceLevel_le o a b hab x
  ext y
  rw [Finset.mem_filter,Finset.mem_sdiff,fieldBall_active o y hd hl]
  constructor
  · rintro ⟨⟨hy,_⟩,he⟩
    rw [torusNbr_image hL] at hy
    obtain ⟨⟨j,s⟩,_,rfl⟩ := Finset.mem_image.mp hy
    rw [fieldFaceLevel_step o a b hab hl x hx.le] at he
    by_cases hj : j = a ∨ j = b
    · rw [ite_eq_left hj] at he
      cases s with
      | false => simp only [Bool.false_eq_true,↓reduceIte] at he;omega
      | true =>
        simp only [↓reduceIte] at he
        rw [ite_eq_left he]
        rcases hj with rfl|rfl <;> simp
    · rw [ite_eq_right hj] at he
      omega
  · intro hy
    split_ifs at hy with h
    · have h' (j : Fin d) (hj : j = a ∨ j = b) :
          torusMove x (j,true) ∈ torusNbr x ∧
          ¬ torusDepth o (torusMove x (j,true)) < R := by
        refine ⟨fieldBall_step_mem hL x j,?_⟩
        have bound := fieldFaceLevel_le o a b hab (torusMove x (j,true))
        rw [fieldFaceLevel_step o a b hab hl x hx.le,ite_eq_left hj,ite_eq_left rfl] at bound
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact ⟨h' a (.inl rfl), by simp [fieldFaceLevel_step o a b hab hl x hx.le,h]⟩
      · exact ⟨h' b (.inr rfl), by simp [fieldFaceLevel_step o a b hab hl x hx.le,h]⟩
    · simp at hy

end
end IsingStability.Stopped
