import Plus31Fiber

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {e : V → W}

omit [DecidableEq V] in
theorem ambient_sum (he : Function.Injective e) (x : Spin W) :
    ∑ i, spinSign (x i) =
      (∑ i ∈ Finset.univ \ Finset.univ.image e, spinSign (x i)) +
      ∑ v, spinSign ((x ∘ e) v) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e)) (f := fun i => spinSign (x i))]
  rw [Finset.sum_image he.injOn]
  rfl

theorem ambient_mean (he : Function.Injective e) (h : ℝ) (F f : Spin V → ℝ) :
    mean (fun x : Spin W => F (x ∘ e) + h * ∑ i, spinSign (x i)) (fun x => f (x ∘ e)) =
      mean (fun y => F y + h * ∑ v, spinSign (y v)) f := by
  let w (x : Spin W) := Real.exp (h * ∑ i ∈ Finset.univ \ Finset.univ.image e, spinSign (x i))
  have hw (x y : Spin W) (hx : ∀ i, i ∉ Set.range e → x i = y i) : w x = w y := by
    unfold w
    refine congrArg Real.exp (congrArg (h * ·) (Finset.sum_congr rfl fun i hi => ?_))
    rw [hx i (by rintro ⟨i,rfl⟩; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  have hp : 0 < ∑ x, w x := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [← weighted_mean he w hw hp.ne' _ f,mean]
  have heq (x : Spin W) : Real.exp (F (x ∘ e) + h * ∑ i, spinSign (x i)) =
      w x * Real.exp (F (x ∘ e) + h * ∑ v, spinSign ((x ∘ e) v)) := by
    rw [ambient_sum he x]
    unfold w
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq,mul_left_comm (f _) (w _)]

end
end IsingStability.Stopped.Susc.Free.Light
