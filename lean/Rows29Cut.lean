import Rows29Edges

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L : ℕ} {K : ℝ} (hl : 3 ≤ L)

def exits (A : Finset (TorusSite d L)) :=
  (A ×ˢ Finset.univ).filter fun e => e.2 ∈ torusNbr e.1 ∧ e.2 ∉ A

theorem sum_exits (A : Finset (TorusSite d L)) (f : TorusSite d L → ℝ) :
    ∑ e ∈ exits A, f e.1 =
      ∑ z ∈ A, ∑ j ∈ torusNbr z, if j ∈ A then 0 else f z := by
  rw [exits,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hh : torusNbr z = Finset.univ.filter fun j => j ∈ torusNbr z := by ext; simp
  conv_rhs => rw [hh,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only
  split_ifs <;> tauto

include hl
theorem torus_cut (hK : 0 ≤ K) (A : Finset (TorusSite d L)) (a b : TorusSite d L)
    (ha : a ∈ A) (hb : b ∉ A) :
    pair K (periodic d L) a b ≤ ∑ e ∈ exits A,
      Real.tanh K * pair K (withinEdges A) a e.1 * pair K (periodic d L) e.2 b := by
  simp_rw [← periodic_half hl A,← within_half hl A]
  apply simon_lieb hK (S := fun v => v ∈ A) ha hb
  · intro e he
    obtain ⟨hi,hf⟩ := (mem_halfEdges _).mp he
    exact (mem_halfEdges _).mpr ⟨(Finset.mem_filter.mp hi).1,hf⟩
  · intro e he
    exact (Finset.mem_filter.mp ((mem_halfEdges _).mp he).1).2
  · rintro ⟨x,y⟩ h h' hh
    obtain ⟨hp,hf⟩ := (mem_halfEdges _).mp h
    have hu : ¬(x ∈ A ∧ y ∈ A) :=
      fun he => h' ((mem_halfEdges _).mpr ⟨Finset.mem_filter.mpr ⟨hp,he⟩,hf⟩)
    change x ∈ A ∨ y ∈ A at hh
    have he : x ∈ A ∧ y ∉ A := hf.elim id (fun hv => by
      have hu' : x ∈ A ↔ y ∈ A := hv.1
      tauto)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he.1,Finset.mem_univ y⟩,
      (periodic_mem x y).mp hp,he.2⟩,he⟩

omit hl in
theorem pair_shift (K : ℝ) (x y : TorusSite d L) :
    ∑ j, pair K (periodic d L) x j = ∑ j, pair K (periodic d L) y j := by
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
  refine Fintype.sum_equiv g _ _ fun j => ?_
  have h := pair_image K (periodic d L) x j g.injective
  rw [he, show g x = y from torusTranslation_here x y] at h
  exact h.symm

end
end IsingStability.Stopped.Susc.Free.SL
