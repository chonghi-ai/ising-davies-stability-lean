import Plus31Bonds

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Edges V} {K H : ℝ}

def mag (i : V) (x : Spin V) := spinSign (x i)
def pairSign (o b : V) (x : Spin V) := mag o x * mag b x
def gap (W : Rep V) (o b : V) :=
  obs W (pairSign o b) (fun _ => 1) - obs W (mag o) (mag b)

theorem gap_eq (W : Rep V) (o b : V) :
    gap W o b = ∑ x, ∑ y, mag o x * (mag b x - mag b y) * W x y := by
  simp only [gap,obs,pairSign,mul_one,mul_sub,sub_mul,Finset.sum_sub_distrib]

omit [Fintype V] [DecidableEq V] in
theorem edge_zero (K : ℝ) (x y : Spin V) (e : V × V)
    (hn : decide (x e.1 = y e.1) ≠ decide (x e.2 = y e.2)) :
    edge K e x y = 0 := by
  cases h : x e.1 <;> cases i : y e.1 <;> cases j : x e.2 <;> cases k : y e.2 <;>
    norm_num [h,i,j,k,edge,line,spinSign] at hn <;> norm_num [h,i,j,k,edge,line,spinSign]

theorem same_component {x y : Spin V} (hw : bonds2 K A x y ≠ 0) {b : V}
    (hn : x b ≠ y b) {v : V} (hv : v ∈ block A b) : x v ≠ y v := by
  let z : Spin V := fun i => decide (x i = y i)
  have hz : SL.FK.Sat Prod.fst Prod.snd A z := by
    intro e he
    by_contra h
    exact hw (Finset.prod_eq_zero he (edge_zero K x y e h))
  have h := (mem_block _ _ _).mp hv z hz
  exact fun h' => by simp [z,hn,h'] at h

theorem ghost_close (K : ℝ) (A : Edges V) (h : V → ℝ) (o b : V) :
    gap (layer K A h Finset.univ) o b = gap (layer K A h (Finset.univ \ block A b)) o b := by
  rw [gap_eq,gap_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hw : bonds2 K A x y = 0
  · simp [layer,hw]
  by_cases hn : x b = y b
  · simp [mag,hn]
  have hc : ghosts h (block A b) x y = 1 := by
    refine Finset.prod_eq_one fun v hv => ?_
    have hd := same_component hw hn hv
    cases hx : x v <;> cases hy : y v <;> norm_num [site,spinSign,hx,hy] at hd <;> norm_num [site,spinSign,hx,hy]
  have he : ghosts h (Finset.univ \ block A b) x y = ghosts h Finset.univ x y := by
    exact (mul_one _).symm.trans ((congrArg (_ * ·) hc.symm).trans
      (Finset.prod_sdiff (Finset.subset_univ (block A b))))
  simp only [layer,he]

end
end IsingStability.Stopped.Susc.Free.Light
