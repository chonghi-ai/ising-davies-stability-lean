import Sharp29Expand

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [DecidableEq L]
theorem split_subsets {H I : Finset L} (hi : I ⊆ H) (F : Finset L → ℝ) :
    ∑ A ∈ H.powerset, F A =
    ∑ D ∈ (H \ I).powerset, ∑ B ∈ I.powerset, F (D ∪ B) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun z _ => z.1 ∪ z.2)
  · rintro ⟨D,B⟩ hz
    simp only [Finset.mem_product,Finset.mem_powerset] at hz ⊢
    exact Finset.union_subset (hz.1.trans Finset.sdiff_subset) (hz.2.trans hi)
  · rintro ⟨D,B⟩ hz ⟨D',B'⟩ hz' he
    simp only [Finset.mem_product,Finset.mem_powerset] at hz hz'
    have hu (D B : Finset L) (hd : D ⊆ H \ I) (hb : B ⊆ I) :
        (D,B) = ((D ∪ B) \ I,(D ∪ B) ∩ I) := by
      apply Prod.ext <;> ext e <;> simp <;> grind
    dsimp at he ⊢
    rw [hu D B hz.1 hz.2,hu D' B' hz'.1 hz'.2,he]
  · intro A ha
    rw [Finset.mem_powerset] at ha
    refine ⟨(A \ I,A ∩ I),?_,?_⟩
    · simp only [Finset.mem_product,Finset.mem_powerset]
      exact ⟨fun i h => Finset.mem_sdiff.mpr ⟨ha (Finset.mem_sdiff.mp h).1,
        (Finset.mem_sdiff.mp h).2⟩,Finset.inter_subset_right⟩
    · ext i
      simp
  · exact fun _ _ => rfl

end
end IsingStability.Stopped.Susc.Free.SL.FK
