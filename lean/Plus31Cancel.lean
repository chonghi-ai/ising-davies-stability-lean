import Plus31Switch
import Switch27Parity

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Edges V} {K H : ℝ}

def rotate (A : Edges V) (b : V) : Spin V := fun v => decide (v ∉ block A b)

theorem line_rot (A : Edges V) (b : V) (x : Spin V) (e : V × V) (he : e ∈ A) :
    line e (turn (rotate A b) x) = line e x := by
  have hh (i : V) : spinSign ((turn (rotate A b)) x i) = spinSign (rotate A b i) * spinSign (x i) :=
    (sign_at i).2 _ _
  rw [line,hh,hh,mul_mul_mul_comm]
  have hv : rotate A b e.1 = rotate A b e.2 := by simp [rotate,respect A b he]
  rw [hv,SL.edge_square,one_mul]
  rfl

theorem layer_rot (K : ℝ) (A : Edges V) (h : V → ℝ) (b : V) (x y : Spin V) :
    let W := layer K A h (Finset.univ \ block A b)
    W (turn (rotate A b) x) (turn (rotate A b) y) = W x y := by
  dsimp only [layer]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hv' := (Finset.mem_sdiff.mp hv).2
    simp [site,turn,rotate,hv']
  refine Finset.prod_congr rfl fun e he => ?_
  rw [edge,line_rot A b x e he,line_rot A b y e he,edge]

theorem cancel (K : ℝ) (A : Edges V) (h : V → ℝ) {o b : V} (ho : o ∉ block A b) :
    gap (layer K A h Finset.univ) o b = 0 := by
  rw [ghost_close,gap_eq]
  let W := layer K A h (Finset.univ \ block A b)
  let F := fun x y => mag o x * (mag b x - mag b y) * W x y
  let e := turn (rotate A b)
  have he (x y : Spin V) : F (e x) (e y) = -F x y := by
    have hv (i : V) (u : Spin V) : mag i (e u) = spinSign (rotate A b i) * mag i u :=
      (sign_at i).2 _ _
    have hb : spinSign (rotate A b b) = -1 := by simp [rotate,self_mem,spinSign]
    have ht : spinSign (rotate A b o) = 1 := by simp [rotate,ho,spinSign]
    unfold F
    rw [hv,hv,hv,hb,ht,show W (e x) (e y) = W x y from layer_rot K A h b x y]
    ring
  have hd : (∑ x, ∑ y, F x y) = -(∑ x, ∑ y, F x y) := by
    calc
      _ = ∑ x, ∑ y, F (e x) (e y) := by
        rw [← e.sum_comp (fun x => ∑ y, F x y)]
        exact Finset.sum_congr rfl fun x _ => (e.sum_comp (F (e x))).symm
      _ = _ := by simp only [he,Finset.sum_neg_distrib]
  change (∑ x, ∑ y, F x y) = 0
  linarith only [hd]

end
end IsingStability.Stopped.Susc.Free.Light
