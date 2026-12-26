import Geo30Plan

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L m : ℕ} {I : Finset (TorusSite d L)} {j : Fin d}

theorem interval (hm : 256 ≤ m) (hs : 4*m ≤ 3*L) (ha : Arc I j m) : Split I j m := by
  obtain ⟨_,g,hg,he,hu,hI⟩ := ha
  let X := fun i => I.filter fun x => g (x j) < 3*m/8 + off m i
  let Y := fun i => I.filter fun x => 3*m/8 + off m i + width m ≤ g (x j)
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
      have h := hI y (Finset.mem_filter.mp hy).1
      refine le_trans ?_ (depth x y j)
      rw [← he]
      unfold cyclic
      omega
    · refine shifted (by omega : 3*m/8 + off m i ≤ L) (by omega : m ≤ L) g hg he hu ?_
      intro x hx
      obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hx
      have hh := hI x h
      simp only [X,Finset.mem_filter,h,true_and] at n
      unfold roll
      split <;> omega
    · refine ⟨Or.inr (by omega),g,hg,he,hu,?_⟩
      intro x hx
      obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hx
      simp only [Y,Finset.mem_filter,h,true_and] at n
      omega
  · intro i k hik _ x hx h₁ h₂ h₃ h₄
    have ha := successive (m := m) hik
    simp only [X,Y,Finset.mem_filter,hx,true_and] at h₁ h₂ h₃ h₄
    omega

end
end IsingStability.Stopped.Geo
