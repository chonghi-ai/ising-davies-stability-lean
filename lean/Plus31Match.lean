import Plus31Trunc

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Flipping just the second copy is weight preserving after the component's
    ghost factors have been removed. -/
theorem blue_flip (K : ℝ) (A : Edges V) (h : V → ℝ) (b : V) (x y : Spin V) :
    let W := layer K A h (Finset.univ \ block A b)
    W x (turn (rotate A b) y) = W x y := by
  dsimp only [layer]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_sdiff.mp hv).2
    simp [site,turn,rotate,hv']
  refine Finset.prod_congr rfl fun e he => ?_
  rw [edge,line_rot A b y e he,edge]

theorem closed_odd (K : ℝ) (A : Edges V) (h : V → ℝ) (o b : V) :
    obs (layer K A h (Finset.univ \ block A b)) (mag o) (mag b) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  let W := layer K A h (Finset.univ \ block A b)
  let F := fun y => mag o x * mag b y * W x y
  let e := turn (rotate A b)
  have he (y) : F (e y) = -F y := by
    have hv : mag b (e y) = spinSign (rotate A b b) * mag b y := (sign_at b).2 _ _
    have hb : spinSign (rotate A b b) = -1 := by simp [rotate,self_mem,spinSign]
    unfold F
    rw [hv,hb,show W x (e y) = W x y from blue_flip K A h b x y]
    ring
  have hd : (∑ y, F y) = -(∑ y, F y) := by
    calc
      _ = ∑ y, F (e y) := (e.sum_comp F).symm
      _ = _ := by simp only [he,Finset.sum_neg_distrib]
  change (∑ y, F y) = 0
  linarith only [hd]

/-- Two sources on the first copy minus split sources equals precisely
    the first term restricted to closed ghost edges in the second source's component. -/
theorem ghost_switch (K : ℝ) (A : Edges V) (h : V → ℝ) (o b : V) :
    gap (layer K A h Finset.univ) o b =
      obs (layer K A h (Finset.univ \ block A b)) (pairSign o b) (fun _ => 1) := by
  rw [ghost_close,gap,closed_odd,sub_zero]

theorem gap_nn {K : ℝ} (hK : 0 ≤ K) (A : Edges V) {h : V → ℝ}
    (hh : ∀ v, 0 ≤ h v) (o b : V) : 0 ≤ gap (layer K A h Finset.univ) o b := by
  rw [ghost_switch]
  exact layer_good hK A hh _ _ _ ((sign_at o).mul (sign_at b)) unit

end
end IsingStability.Stopped.Susc.Free.Light
