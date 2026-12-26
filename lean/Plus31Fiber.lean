import Plus31Cube

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {e : V → W}

theorem weighted (he : Function.Injective e) (w : Spin W → ℝ)
    (hw : ∀ x y : Spin W, (∀ i, i ∉ Set.range e → x i = y i) → w x = w y)
    (f : Spin V → ℝ) :
    (Fintype.card (Spin V) : ℝ) * (∑ x : Spin W, w x * f (x ∘ e)) =
      (∑ x, w x) * ∑ y, f y := by
  let ext (y : Spin V) : Spin W := Function.extend e y (fun _ => true)
  have hc (x : Spin W) (y : Spin V) : turn (ext y) x ∘ e = turn (x ∘ e) y := by
    funext i
    have ht : ext y (e i) = y i := he.extend_apply _ _ _
    cases hx : x (e i) <;> cases hy : y i <;> simp [turn,ht,hx,hy]
  have hd (x : Spin W) (y : Spin V) : w (turn (ext y) x) = w x := by
    refine hw _ _ fun i hi => ?_
    have ht : ext y i = true := Function.extend_apply' _ _ _ hi
    simp [turn,ht]
  calc
    _ = ∑ y : Spin V, ∑ x : Spin W, w (turn (ext y) x) * f (turn (ext y) x ∘ e) := by
      simp_rw [show ∀ y, (∑ x : Spin W, w (turn (ext y) x) * f (turn (ext y) x ∘ e)) =
          (∑ x : Spin W, w x * f (x ∘ e)) from fun y =>
            Equiv.sum_comp (turn (ext y)) (fun x => w x * f (x ∘ e))]
      simp
    _ = ∑ x : Spin W, ∑ y : Spin V, w x * f (turn (x ∘ e) y) := by
      simp_rw [hc,hd]
      exact Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum,Equiv.sum_comp,← Finset.sum_mul]

theorem weighted_mean (he : Function.Injective e) (w : Spin W → ℝ)
    (hw : ∀ x y : Spin W, (∀ i, i ∉ Set.range e → x i = y i) → w x = w y)
    (hp : (∑ x, w x) ≠ 0) (U f : Spin V → ℝ) :
    (∑ x, w x * (f (x ∘ e) * Real.exp (U (x ∘ e)))) /
    (∑ x, w x * Real.exp (U (x ∘ e))) = mean U f := by
  have hV : (Fintype.card (Spin V) : ℝ) ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ hV,weighted he w hw (fun y => f y * Real.exp (U y)),
    weighted he w hw (fun y => Real.exp (U y)),mul_div_mul_left _ _ hp]
  rfl

end
end IsingStability.Stopped.Susc.Free.Light
