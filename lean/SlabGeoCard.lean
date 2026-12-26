import SlabGeoCompare

/-! # Exact volumes and the identification with the intrinsic horizontal box -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {d n m N M : ℕ}

def slabLayer (hN : 2*n+5 ≤ N) (k : Fin 3) : Fin N :=
  ⟨if k.val = 2 then N-1 else k.val,by split <;> omega⟩

theorem slabLayer_mem (hN : 2*n+5 ≤ N) (k : Fin 3) :
    (slabLayer hN k).val ≤ 1 ∨ (slabLayer hN k).val + 1 = N := by
  simp only [slabLayer]
  split <;> omega

theorem slabLayer_inj (hN : 2*n+5 ≤ N) : Function.Injective (slabLayer hN) := by
  intro i j h
  simp only [slabLayer,Fin.ext_iff] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem slabLayer_range (hN : 2*n+5 ≤ N) (z : Fin N) (hz : z.val ≤ 1 ∨ z.val + 1 = N) :
    ∃ k : Fin 3, slabLayer hN k = z := by
  rcases hz with hz|hz
  · exact ⟨⟨z.val,by omega⟩,Fin.ext (by simp only [slabLayer]; split <;> omega)⟩
  · exact ⟨⟨2,by decide⟩,Fin.ext (by simp only [slabLayer,ite_true]; omega)⟩

theorem slabArea_card (d : ℕ) (hN : 2*n+5 ≤ N) :
    (slabArea d N n).card = 3*(2*n+3)^d := by
  let f (p : Fin 3 × TorusSite d (2*n+3)) : TorusSite (d+1) N :=
    Fin.cons (slabLayer hN p.1) (fun j : Fin d => ⟨(p.2 j).val,by omega⟩)
  have hf : Function.Injective f := by
    intro p q h
    apply Prod.ext
    · apply slabLayer_inj hN
      simpa only [f,Fin.cons_zero] using congrFun h 0
    funext j
    apply Fin.ext
    simpa only [f,Fin.cons_succ] using congrArg Fin.val (congrFun h j.succ)
  have he : slabArea d N n = Finset.univ.image f := by
    ext x
    rw [slabArea_mem,Finset.mem_image]
    constructor
    · rintro ⟨hv,hh⟩
      obtain ⟨z,hz⟩ := slabLayer_range hN _ hv
      refine ⟨(z,fun j => ⟨(x j.succ).val,by have := hh j; omega⟩),Finset.mem_univ _,?_⟩
      funext j
      cases j using Fin.cases with
      | zero => simpa only [f,Fin.cons_zero] using hz
      | succ j => simp [f]
    · rintro ⟨p,_,rfl⟩
      simp only [f,Fin.cons_zero,Fin.cons_succ]
      exact ⟨slabLayer_mem hN _,fun j => by omega⟩
  rw [he,Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, torusSite_card]

abbrev slabBox (d n : ℕ) := Fin d → Fin (2*n+1)

def slabBoxCentre (d n : ℕ) : slabBox d n := fun _ => ⟨n,by omega⟩

def slabBoxEquiv (d : ℕ) (hN : 2*n+5 ≤ N) : slabBox d n ≃ ↥(slabCore d N n) where
  toFun p :=
    ⟨Fin.cons ⟨0,by omega⟩ (fun j : Fin d => ⟨(p j).val+1,by omega⟩),by
      rw [slabCore_mem]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact ⟨trivial,fun j => by omega⟩⟩
  invFun i := fun j => ⟨(i.val j.succ).val-1,by have := slabCore_coord i j; omega⟩
  left_inv p := by
    funext j
    apply Fin.ext
    simp
  right_inv i := by
    apply slabCore_ext
    intro j
    simp only [Fin.cons_succ]
    have := slabCore_coord i j
    omega

theorem slabBoxEquiv_coord (hN : 2*n+5 ≤ N) (i : slabBox d n) (j : Fin d) :
    ((slabBoxEquiv d hN i).val j.succ).val = (i j).val+1 := by
  simp [slabBoxEquiv]

theorem slabBoxEquiv_centre (d : ℕ) (hN : 2*n+5 ≤ N) :
    slabBoxEquiv d hN (slabBoxCentre d n) = slabCentre d hN := by
  apply slabCore_ext
  intro k
  rw [slabBoxEquiv_coord,slabCentre_coord]
  rfl

theorem slabCore_card (d : ℕ) (hN : 2*n+5 ≤ N) :
    (slabCore d N n).card = (2*n+1)^d := by
  simpa [slabBox] using (Fintype.card_congr (slabBoxEquiv d hN)).symm

end
end IsingStability.Stopped
