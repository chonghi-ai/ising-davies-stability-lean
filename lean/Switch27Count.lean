import Switch27Map

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
/-- Sum comparison with a recoverable label and no default label.
The statement allows an empty label type. -/
theorem sum_labelled {L X Y : Type} [DecidableEq L] [DecidableEq Y]
    (T : Finset L) (s : Finset X) (r : L → Finset Y)
    (w : X → ℝ) (z : Y → ℝ) (f : L → X → Y) (g : L → Y → X)
    (hz : ∀ y, 0 ≤ z y)
    (h : ∀ x ∈ s, ∃ i ∈ T, f i x ∈ r i ∧ g i (f i x) = x ∧ w x = z (f i x)) :
    ∑ x ∈ s, w x ≤ ∑ i ∈ T, ∑ y ∈ r i, z y := by
  classical
  let tag (x : ↥s) := Classical.choose (h x x.property)
  have ht (x : ↥s) : tag x ∈ T ∧ f (tag x) x ∈ r (tag x) ∧
      g (tag x) (f (tag x) x) = x ∧ w x = z (f (tag x) x) :=
    Classical.choose_spec (h x x.property)
  let send (x : ↥s) : Σ _ : L, Y := ⟨tag x,f (tag x) x⟩
  let undo (y : Σ _ : L, Y) := g y.1 y.2
  have recover (x : ↥s) : undo (send x) = x := (ht x).2.2.1
  rw [← Finset.sum_attach s w,← Finset.sum_sigma (σ := fun _ : L => Y) T r
    (fun y => z y.2)]
  apply Finset.sum_le_sum_of_injOn send
  · intro x _ y _ hxy
    apply Subtype.ext
    exact (recover x).symm.trans ((congrArg undo hxy).trans (recover y))
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sigma.mpr ⟨(ht x).1,(ht x).2.1⟩
  · exact fun x _ => (ht x).2.2.2.le
  exact fun y _ _ => hz y.2

end Susc.Free.SL
end
end IsingStability.Stopped
