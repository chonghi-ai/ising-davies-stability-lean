import Free26Edges

/-! # Zero interaction outside an injection exactly recovers the smaller Gibbs law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {e : V → W} {K : ℝ}

theorem restriction (he : Function.Injective e) (f : Spin V → ℝ) :
    (Fintype.card (Spin V) : ℝ) * ∑ x : Spin W, f (x ∘ e) =
      (Fintype.card (Spin W) : ℝ) * ∑ y : Spin V, f y := by
  let ext (y : Spin V) : Spin W := Function.extend e y (fun _ => false)
  have hc (x : Spin W) (y : Spin V) : turn (ext y) x ∘ e = turn (x ∘ e) y := by
    funext i
    have ht : ext y (e i) = y i := he.extend_apply _ _ _
    cases hx : x (e i) <;> cases hy : y i <;> simp [turn,ht,hx,hy]
  calc
    _ = ∑ y : Spin V, ∑ x : Spin W, f (turn (ext y) x ∘ e) := by
      simp_rw [show ∀ y, (∑ x : Spin W, f (turn (ext y) x ∘ e)) =
          (∑ x : Spin W, f (x ∘ e)) from fun y =>
            Equiv.sum_comp (turn (ext y)) (fun x => f (x ∘ e))]
      simp
    _ = ∑ x : Spin W, ∑ y : Spin V, f (turn (x ∘ e) y) := by
      simp_rw [hc]
      exact Finset.sum_comm
    _ = _ := by simp [Equiv.sum_comp]

theorem pair_image (K : ℝ) (E : Finset (V × V)) (i j : V)
    (he : Function.Injective e) :
    pair K (E.image (Prod.map e e)) (e i) (e j) = pair K E i j := by
  have hu (x : Spin W) : field K (E.image (Prod.map e e)) x = field K E (x ∘ e) := by
    rw [field,Finset.sum_image (he.prodMap he).injOn]
    rfl
  let a (x : Spin V) := spinSign (x i) * spinSign (x j) * Real.exp (field K E x)
  let b (x : Spin V) := Real.exp (field K E x)
  simp only [pair,hu]
  change (∑ x : Spin W, a (x ∘ e)) / (∑ x : Spin W, b (x ∘ e)) =
    (∑ y : Spin V, a y) / (∑ y : Spin V, b y)
  have hV : (Fintype.card (Spin V) : ℝ) ≠ 0 := by positivity
  have hW : (Fintype.card (Spin W) : ℝ) ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ hV,restriction he a,restriction he b,mul_div_mul_left _ _ hW]

theorem pair_subgraph (hK : 0 ≤ K) {E : Finset (V × V)} {F : Finset (W × W)}
    (he : Function.Injective e) (hs : ∀ i j, (i,j) ∈ E → (e i,e j) ∈ F) (i j : V) :
    pair K E i j ≤ pair K F (e i) (e j) := by
  rw [← pair_image K E i j he]
  refine pair_mono hK ?_ _ _
  intro p hp
  obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hp
  exact hs u v h

end Susc.Free
end
end IsingStability.Stopped
