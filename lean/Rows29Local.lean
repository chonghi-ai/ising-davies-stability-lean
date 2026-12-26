import Rows29Equiv
import SpeedGeometry

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L r : ℕ} {K : ℝ} (hl : 3 ≤ L)

theorem shift_pair (K : ℝ) (x y z : TorusSite d L) :
    pair K (periodic d L) y (torusTranslation x y z) = pair K (periodic d L) x z := by
  let g := torusTranslation x y
  have he : (periodic d L).image (Prod.map g g) = periodic d L := by
    ext ⟨i,j⟩
    rw [Finset.mem_image,periodic_mem]
    constructor
    · rintro ⟨⟨u,v⟩,hu,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (torusTranslation_nbr x y u v).mp ((periodic_mem _ _).mp hu)
    intro hij
    obtain ⟨u,rfl⟩ := g.surjective i
    obtain ⟨v,rfl⟩ := g.surjective j
    exact ⟨(u,v),(periodic_mem _ _).mpr ((torusTranslation_nbr x y _ _).mpr hij),rfl⟩
  have h := pair_image K (periodic d L) x z g.injective
  rwa [he,show g x = y from torusTranslation_here x y] at h

theorem place_depth (hr : 2*r+1 ≤ L) {z : PhaseSite d} (hz : z ∈ cube d r) :
    torusDepth (place r hl 0) (place r hl z) ≤ d*r := by
  apply le_trans (b := ∑ _ : Fin d, r)
  · apply Finset.sum_le_sum
    intro i _
    have ha := place_val hl hr hz i
    have hb := place_val hl hr (zero_in d r) i
    simp only [Pi.zero_apply] at hb
    have hc := abs_le.mp ((cube_mem z).mp hz i)
    unfold coordDist coordGap
    omega
  simp

theorem place_lower (hr : 2*r+1 ≤ L) {z : PhaseSite d} (hz : z ∈ cube d r) (i : Fin d) :
    (z i).natAbs ≤ torusDepth (place r hl 0) (place r hl z) := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    coordDist (place r hl 0 j) (place r hl z j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  have ha := place_val hl hr hz i
  have hb := place_val hl hr (zero_in d r) i
  simp only [Pi.zero_apply] at hb
  have hc := abs_le.mp ((cube_mem z).mp hz i)
  unfold coordDist coordGap
  omega

include hl
theorem shift_depth (x y z : TorusSite d L) :
    torusDepth y (torusTranslation x y z) ≤ torusDepth x z := by
  have hh {u : TorusSite d L} {n : ℕ} (h : TorusWalk x u n) :
      TorusWalk y (torusTranslation x y u) n := by
    induction h with
    | nil => rw [torusTranslation_here]; exact TorusWalk.nil
    | step _ h' ih => exact TorusWalk.step ih ((torusTranslation_nbr _ _ _ _).mp h')
  exact torusDepth_le_walk (hh (torusDepth_walk hl x z))

end
end IsingStability.Stopped.Susc.Free.SL
