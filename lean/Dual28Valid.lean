import Dual28Paint

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A : Finset Bond} {n : ℕ} {i j : ℤ}

theorem paint_top (h : Touched n A) (hj : (n : ℤ) < |j|) (i : ℤ) :
    paint n A i j = true := by
  generalize hk : ((n:ℤ)+1-i).toNat = k
  induction k generalizing i with
  | zero => exact paint_right (by omega)
  | succ k ih =>
    rw [paint_step h i j,hor_off h (.inr hj),ih (i+1) (by omega)]
    rfl

theorem paint_side (h : Touched n A) (hc : Closed A)
    (hi : (n : ℤ) < |i|) (j : ℤ) : paint n A i j = true := by
  generalize hk : ((n:ℤ)+1-j).toNat = k
  induction k generalizing j with
  | zero => exact paint_top h (lt_of_lt_of_le (by omega) (le_abs_self j)) i
  | succ k ih =>
    have hh := paint_v h hc i j
    rw [ver_off h hi,ih (j+1) (by omega)] at hh
    cases he : paint n A i j
    · rw [he] at hh
      contradiction
    rfl

theorem closed_valid (h : Touched n A) (hc : Closed A) : Valid n A := by
  refine ⟨fun z => paint n A (z 0) (z 1),fun z hz => ?_,fun e => ?_⟩
  · rw [← pt_repr z,pt_cube] at hz
    by_cases hi : (n:ℤ) < |z 0|
    · exact paint_side h hc hi _
    exact paint_top h (lt_of_not_ge fun hj => hz ⟨le_of_not_gt hi,hj⟩) _
  obtain ⟨p,d⟩ := e
  rw [← pt_repr p]
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl
  · rw [tip_h,← hit_eq]
    exact paint_h h _ _
  rw [tip_v,← hit_eq]
  exact paint_v h hc _ _
end
end IsingStability.Stopped.Susc.Free.Pei
