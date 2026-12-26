import Geo30Plan

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L m : ℕ} {I : Finset (TorusSite d L)} {j : Fin d}

theorem cycle (hl : 256 ≤ L) : Split I j L := by
  let X := fun i => I.filter fun x => off L i + width L ≤ (x j).val ∧ (x j).val < off L i + L/2
  let Y := fun i => I.filter fun x => (x j).val < off L i ∨ off L i + L/2 + width L ≤ (x j).val
  refine ⟨X,Y,?_,?_⟩
  · intro i hi
    have hb := budget hi
    refine ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,Finset.disjoint_left.mpr ?_,
      ?_,?_,?_⟩
    · intro x hx hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega
    · intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      refine le_trans ?_ (depth x y j)
      unfold coordDist coordGap
      omega
    · refine shifted (by omega : off L i + L/2 ≤ L) le_rfl Fin.val Fin.val_injective
        (fun _ _ => rfl) (fun x => x.isLt) ?_
      intro x hx
      obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hx
      simp only [X,Finset.mem_filter,h,true_and] at n
      unfold roll
      split <;> omega
    · refine shifted (by omega : off L i ≤ L) le_rfl Fin.val Fin.val_injective
        (fun _ _ => rfl) (fun x => x.isLt) ?_
      intro x hx
      obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hx
      simp only [Y,Finset.mem_filter,h,true_and] at n
      unfold roll
      split <;> omega
  · intro i k hik hk x hx h₁ h₂ h₃ h₄
    have ha := successive (m := L) hik
    have hb := budget hk
    simp only [X,Y,Finset.mem_filter,hx,true_and] at h₁ h₂ h₃ h₄
    omega

end
end IsingStability.Stopped.Geo
