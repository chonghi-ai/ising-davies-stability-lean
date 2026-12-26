import Reverse26Image

/-! # Measurable readouts constant on fibres on one full set -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


open MeasurableSpace
variable {X Y V : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace V]
variable {P : Measure X} {f : X → Y} {G : X → Prop}

structure SectionOn (P : Measure X) (f : X → Y) (G : X → Prop) where
  domain : Set X
  measurable : MeasurableSet domain
  good : ∀ x ∈ domain, G x
  full : domain ∈ ae P
  image : MeasurableSet (f '' domain)
  pick : Y → X
  base : X
  keeps : ∀ y ∈ f '' domain, pick y ∈ domain ∧ f (pick y) = y
  outside : ∀ y ∉ f '' domain, pick y = base

theorem sectionOn_exists [StandardBorelSpace X] [StandardBorelSpace Y] [IsProbabilityMeasure P]
    (hf : Measurable f) (hg : ∀ᵐ x ∂P, G x) : Nonempty (SectionOn P f G) := by
  classical
  obtain ⟨N,hn,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have he : Nᶜ ∈ ae P := by simpa [mem_ae_iff] using hz
  obtain ⟨C,hC,hc,hu⟩ := graph_support hf _ hm.compl he
  let E := Nᶜ ∩ f ⁻¹' C
  have hi : f '' E = C := by
    refine Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hc hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  obtain ⟨a,_⟩ := hg.exists
  let g (y : Y) := if h : y ∈ f '' E then Classical.choose h else a
  refine ⟨E,hm.compl.inter (hf hC),fun x hx => by_contra fun h => hx.1 (hn h),
    inter_mem he (ae_of_ae_map hf.aemeasurable hu),hi.symm ▸ hC,g,a,?_,?_⟩
  · intro y hy
    rw [show g y = _ from dite_eq_left hy]
    exact Classical.choose_spec hy
  exact fun y hy => dite_eq_right hy

theorem SectionOn.read [StandardBorelSpace X] [StandardBorelSpace V]
    [StandardBorelSpace Y] (L : SectionOn P f G)
    (hf : Measurable f) (H : V → X → Prop)
    (hm : MeasurableSet {p : V × X | H p.1 p.2})
    (he : ∀ v x x', G x → G x' → f x = f x' → (H v x ↔ H v x')) :
    MeasurableSet {p : V × Y | H p.1 (L.pick p.2)} := by
  let _ := L.measurable.standardBorel
  let F (p : V × ↥L.domain) := (p.1,f p.2.val)
  have hF : Measurable F := measurable_fst.prodMk (hf.comp measurable_snd.subtypeVal)
  have hr : Set.range F = Set.univ ×ˢ (f '' L.domain) := by
    ext p
    exact ⟨by rintro ⟨q,rfl⟩; exact ⟨trivial,_,q.2.property,rfl⟩,
      by rintro ⟨_,x,hx,h⟩; exact ⟨(p.1,⟨x,hx⟩),Prod.ext rfl h⟩⟩
  let A := {p : V × Y | H p.1 (L.pick p.2)}
  have hrm : MeasurableSet (Set.range F) := hr.symm ▸ (MeasurableSet.univ.prod L.image)
  let _ := hrm.standardBorel
  have h₁ : MeasurableSet (A ∩ Set.range F) := by
    apply (hF.measurableSet_preimage_iff_inter_range hrm).mp
    have eq : F ⁻¹' A = {p : V × ↥L.domain | H p.1 p.2.val} := by
      ext p
      obtain ⟨hx,h⟩ := L.keeps (f p.2.val) ⟨_,p.2.property,rfl⟩
      exact he _ _ _ (L.good _ hx) (L.good _ p.2.property) h
    rw [eq]
    exact (measurable_fst.prodMk measurable_snd.subtypeVal) hm
  have h₂ : MeasurableSet (A ∩ (Set.range F)ᶜ) := by
    have eq : A ∩ (Set.range F)ᶜ =
        {p : V × Y | H p.1 L.base} ∩ (Set.range F)ᶜ := by
      ext p
      simp only [Set.mem_inter_iff,Set.mem_compl_iff,hr,Set.mem_prod,Set.mem_univ,true_and]
      exact and_congr_left fun h => by simp only [A,Set.mem_ofPred_eq,L.outside _ h]
    rw [eq]
    exact ((measurable_fst.prodMk measurable_const) hm).inter hrm.compl
  simpa only [← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ] using h₁.union h₂

end Schedule
end ClockGrid
end
end IsingStability.Stopped
