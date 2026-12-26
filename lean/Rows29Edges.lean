import Rows29Orient
import Rows29Move

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L r : ℕ} (hl : 3 ≤ L) {S : Finset (PhaseSite d)}

def withinEdges (A : Finset (TorusSite d L)) :=
  (periodic d L).filter fun e => e.1 ∈ A ∧ e.2 ∈ A

theorem mem_withinEdges (A : Finset (TorusSite d L)) (i j : TorusSite d L) :
    (i,j) ∈ withinEdges A ↔ j ∈ torusNbr i ∧ i ∈ A ∧ j ∈ A := by
  rw [withinEdges, Finset.mem_filter, periodic_mem]

theorem within_image (hr : 2*r+1 < L) (hs : S ⊆ cube d r) :
    withinEdges (S.image (place r hl)) = (bonds S).image (Prod.map
      (fun x : ↥S => place r hl x.val) (fun x : ↥S => place r hl x.val)) := by
  ext ⟨i,j⟩
  rw [Finset.mem_image,mem_withinEdges]
  constructor
  · rintro ⟨ha,hi,hj⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),(induced_step hl hr hs _ _).mp ha,rfl⟩
  rintro ⟨⟨x,y⟩,he,h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨(induced_step hl hr hs x y).mpr he,Finset.mem_image_of_mem _ x.property,
    Finset.mem_image_of_mem _ y.property⟩

theorem within_pair (hr : 2*r+1 < L) (hs : S ⊆ cube d r)
    (K : ℝ) {x y : PhaseSite d} (hx : x ∈ S) (hy : y ∈ S) :
    pair K (withinEdges (S.image (place r hl))) (place r hl x) (place r hl y) =
      finiteCorr K S x y := by
  let f (z : ↥S) := place r hl z.val
  have hf : Function.Injective f := fun a b he => Subtype.ext
    (place_inj d hl hr.le (hs a.property) (hs b.property) he)
  rw [within_image hl hr hs,finiteCorr_mem K hx hy]
  exact pair_image K (bonds S) ⟨_,hx⟩ ⟨_,hy⟩ hf

include hl
theorem periodic_half (A : Finset (TorusSite d L)) (K : ℝ) (i j : TorusSite d L) :
    corr Prod.fst Prod.snd K (halfEdges A (periodic d L)) i j =
      pair K (periodic d L) i j := by
  apply half_corr
  · rintro ⟨x,y⟩ h
    exact (periodic_mem y x).mpr ((torusNbr_symm x y).mp ((periodic_mem x y).mp h))
  rintro ⟨x,y⟩ h he
  change x = y at he
  subst y
  exact torusNbr_loopless hl x ((periodic_mem x x).mp h)

theorem within_half (A : Finset (TorusSite d L)) (K : ℝ) (i j : TorusSite d L) :
    corr Prod.fst Prod.snd K (halfEdges A (withinEdges A)) i j =
      pair K (withinEdges A) i j := by
  apply half_corr
  · rintro ⟨x,y⟩ h
    obtain ⟨hm,ha,hb⟩ := (mem_withinEdges A x y).mp h
    exact (mem_withinEdges A y x).mpr ⟨(torusNbr_symm x y).mp hm,hb,ha⟩
  rintro ⟨x,y⟩ h he
  change x = y at he
  subst y
  exact torusNbr_loopless hl x ((mem_withinEdges A x x).mp h).1

end
end IsingStability.Stopped.Susc.Free.SL
