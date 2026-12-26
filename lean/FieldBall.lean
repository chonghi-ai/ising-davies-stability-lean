import FieldBallFace
import FieldBallLine

/-! # Field degeneracy for graph balls, Proposition 7.2(c)

Alternating the first signed coordinate along the diagonal face gives a
field-preserving flip, for any centre and any choice of two distinct axes.
The field is computed on the original torus. A witness must differ on the
actual frozen boundary, so modifying arbitrary spins outside cannot suffice.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d L R : ℕ}

variable (o : TorusSite d L) (a b : Fin d) (hab : a ≠ b)

def fieldStripe (y : TorusSite d L) : Bool := decide (signedCoord (o a) (y a) % 2 = 0)

def fieldStripeFlip (R : ℕ) (y : TorusSite d L) : Bool :=
  if fieldFaceLevel o a b y = R then !(fieldStripe o a y) else fieldStripe o a y

include hab in
theorem fieldStripe_alternates (hl : 2*R+3 ≤ L) (x : TorusSite d L)
    (hx : torusDepth o x ≤ R) :
    fieldStripe o a (torusMove x (a,true)) = !(fieldStripe o a (torusMove x (b,true))) := by
  simp only [fieldStripe,torusMove,Function.update_self, Function.update_of_ne hab,
    signedCoord_ball_move _ _ hl (signedCoord_bound o x hx a), ↓reduceIte]
  by_cases h : signedCoord (o a) (x a) % 2 = 0
  · have hh : (signedCoord (o a) (x a) + 1) % 2 ≠ 0 := by omega
    simp [h,hh]
  · have hh : (signedCoord (o a) (x a) + 1) % 2 = 0 := by omega
    simp [h,hh]

include hab in
theorem fieldStripe_same (hd : 0 < d) (hl : 2*R+3 ≤ L) :
    frozenField (activeSites (geoBall o R)) (fieldStripe o a) =
      frozenField (activeSites (geoBall o R)) (fieldStripeFlip o a b R) := by
  funext i
  let x := i.val
  have hx := (fieldBall_active o x hd hl).mp i.property
  let f (y : TorusSite d L) := spinSign (fieldStripe o a y) - spinSign (!(fieldStripe o a y))
  have hw (y : TorusSite d L) :
      spinSign (fieldStripe o a y) - spinSign (fieldStripeFlip o a b R y) =
      if fieldFaceLevel o a b y = R then f y else 0 := by
    unfold fieldStripeFlip
    split <;> simp [f]
  have hne : torusMove x (a,true) ≠ torusMove x (b,true) := by
    intro h
    have he := torusMove_inj (by omega : 3 ≤ L) x h
    exact hab (congrArg Prod.fst he)
  apply sub_eq_zero.mp
  unfold frozenField
  rw [← Finset.sum_sub_distrib]
  simp only [hw]
  rw [← Finset.sum_filter,fieldFace_neighbors o a b hab hd hl x hx]
  split
  · rw [Finset.sum_insert (show torusMove x (a,true) ∉ ({torusMove x (b,true)} : Finset _)
      by simp [hne]), Finset.sum_singleton]
    unfold f
    rw [fieldStripe_alternates o a b hab hl x hx.le, Bool.not_not]
    abel
  · exact Finset.sum_empty

include hab in
theorem fieldStripe_witness (hd : 0 < d) (hl : 2*R+3 ≤ L) :
    ∃ y ∈ geoBall o R \ activeSites (geoBall o R),
       fieldStripe o a y ≠ fieldStripeFlip o a b R y := by
  obtain ⟨y,hy,he⟩ := fieldFace_reached o a b hab hl
  have hu := (mem_geoBall o y R).mp hy
  have hl' := fieldFaceLevel_le o a b hab y
  refine ⟨y,(fieldBall_boundary _ _ hd hl).mpr (by omega),?_⟩
  simp [fieldStripeFlip,he]

theorem fieldBall_collision_iff (hd : 0 < d) (hR : 1 ≤ R) (hl : 2*R+3 ≤ L) :
    (∃ τ υ : Spin (TorusSite d L), frozenField (activeSites (geoBall o R)) τ =
      frozenField (activeSites (geoBall o R)) υ ∧
      ∃ y ∈ geoBall o R \ activeSites (geoBall o R), τ y ≠ υ y) ↔ R = 1 ∨ 2 ≤ d := by
  constructor
  · rintro ⟨τ,υ,he,y,hy,hne⟩
    by_contra! h
    have h1 : d = 1 := by omega
    subst d
    exact hne (fieldLine_injective o (by omega) hl τ υ he y hy)
  · intro h
    by_cases hd' : 2 ≤ d
    · let i : Fin d := ⟨0,by omega⟩
      let j : Fin d := ⟨1,by omega⟩
      have hij : i ≠ j := by intro he; have := congrArg Fin.val he; simp [i,j] at this
      exact ⟨_,_,fieldStripe_same o i j hij hd hl,fieldStripe_witness o i j hij hd hl⟩
    have h1 : d = 1 := by omega
    have h2 : R = 1 := by omega
    subst d R
    exact fieldLine_radius_one o hl

end
end IsingStability.Stopped
