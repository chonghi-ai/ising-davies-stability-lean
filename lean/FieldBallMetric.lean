import FrozenBoundary
import BallCounting

/-! # Active sites on nonwrapping balls

We work with the actual torus, including its coordinate seams. Each coordinate
allows steps in both signed directions from every point of the ball.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d L R : ℕ}

theorem signedCoord_ball_move (j x : Fin L) (hl : 2*R+3 ≤ L)
    (hx : -(R : ℤ) ≤ signedCoord j x ∧ signedCoord j x ≤ R) (b : Bool) :
    signedCoord j (coordMove x b) = signedCoord j x + (if b then 1 else -1) := by
  cases b <;> simp only [coordMove,signedCoord,Bool.false_eq_true,↓reduceIte] at * <;>
    split_ifs at * <;> simp only at * <;> omega

theorem torusDepth_up (o x : TorusSite d L) (hd : 0 < d) (hl : 2*R+3 ≤ L)
    (hx : torusDepth o x ≤ R) :
    ∃ y ∈ torusNbr x, torusDepth o y = torusDepth o x + 1 := by
  let i : Fin d := ⟨0,hd⟩
  let b := decide (0 ≤ signedCoord (o i) (x i))
  let y := torusMove x (i,b)
  have h : torusDepth o y + coordDist (o i) (x i) =
      torusDepth o x + coordDist (o i) (y i) :=
    torusDepth_cancel o x y i (fun _ hj => (Function.update_of_ne hj _ _).symm)
  have hy : y i = coordMove (x i) b := Function.update_self _ _ _
  rw [hy, ← signedCoord_abs, ← signedCoord_abs,
    signedCoord_ball_move _ _ hl (signedCoord_bound o x hx i)] at h
  refine ⟨y,?_,?_⟩
  · rw [torusNbr_image (by omega : 3 ≤ L)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (i,b))
  · simp only [b,decide_eq_true_eq] at h
    split_ifs at h <;> omega

theorem fieldBall_active (o x : TorusSite d L) (hd : 0 < d) (hl : 2*R+3 ≤ L) :
    x ∈ activeSites (geoBall o R) ↔ torusDepth o x < R := by
  rw [mem_activeSites]
  constructor
  · intro hs
    have hx := (mem_geoBall o x R).mp (hs (Finset.mem_insert_self _ _))
    obtain ⟨y,hy,hh⟩ := torusDepth_up o x hd hl hx
    have h := (mem_geoBall o y R).mp (hs (Finset.mem_insert_of_mem hy))
    omega
  · intro hx y hy
    rw [mem_geoBall]
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact hx.le
    · exact (torusDepth_step o x y h).trans hx

theorem fieldBall_boundary (o x : TorusSite d L) (hd : 0 < d) (hl : 2*R+3 ≤ L) :
    x ∈ geoBall o R \ activeSites (geoBall o R) ↔ torusDepth o x = R := by
  rw [Finset.mem_sdiff, mem_geoBall, fieldBall_active o x hd hl]
  omega

theorem activeSites_geoBall (o : TorusSite d L) (hd : 0 < d) (hR : 1 ≤ R)
    (hl : 2*R+3 ≤ L) : activeSites (geoBall o R) = geoBall o (R-1) := by
  ext x
  rw [fieldBall_active o x hd hl,mem_geoBall]
  omega

end
end IsingStability.Stopped
