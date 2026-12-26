import Minus31Flip

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (p q : L → V) (b : V) (E : Finset L)

theorem field_gain (S : Finset V) (x : Spin V) (h : ∀ i ∈ S, x i = false) :
    (∑ i, spinSign (flip S x i)) = (∑ i, spinSign (x i)) + 2 * S.card := by
  have he (i : V) : spinSign (flip S x i) =
      spinSign (x i) + if i ∈ S then 2 else 0 := by
    by_cases hi : i ∈ S
    · norm_num [flip,hi,h i hi,spinSign]
    simp [flip,hi]
  simp only [he,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem gain {z : State V L} (hz : z ∈ admissible p q b E) (U : Finset V) (u h : ℝ) :
    let S := inside p q b U z.2
    weight u h z = Real.exp (-2*h*S.card) * u ^ (cut p q S z.2).card *
      weight u h (swap p q S z) := by
  obtain ⟨_,hb,ha⟩ := (allowed _ _ _ _ _).mp hz
  let S := inside p q b U z.2
  have hf : ∀ i ∈ S, z.1 i = false := fun i hi =>
    (((Finset.mem_filter.mp hi).2 _ ha).symm).trans hb
  have he : u ^ z.2.card = u ^ (cut p q S z.2).card * u ^ (z.2 \ cut p q S z.2).card := by
    have hsub : cut p q S z.2 ⊆ z.2 := Finset.filter_subset _ _
    rw [← pow_add,add_comm,Finset.card_sdiff_add_card_eq_card hsub]
  change u ^ z.2.card * _ = _ * (u ^ (z.2 \ cut p q S z.2).card * Real.exp (h * ∑ i, spinSign (flip S z.1 i)))
  rw [he,field_gain S _ hf,show h * ((∑ i,spinSign (z.1 i)) + 2 * S.card) =
      2*h*S.card + h*(∑ i,spinSign (z.1 i)) by ring,Real.exp_add]
  dsimp only [S]
  rw [show -2*h*((inside p q b U z.2).card:ℝ) = -(2*h*(inside p q b U z.2).card) by ring,Real.exp_neg]
  field_simp


end
end IsingStability.Stopped.Susc.Free.SL.Minus

