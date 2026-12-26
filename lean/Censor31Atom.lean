import Censor31Lower

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

open Filter Topology
variable {d L : ℕ} (J h β : ℝ)

theorem common_field (d L : ℕ) :
    ∃ m : ℝ, ∀ (i : TorusSite d L) (x : Spin (TorusSite d L)),
      isingProb 1 m ≤ torusProb J h β i x := by
  let u (z : TorusSite d L × Spin (TorusSite d L)) :=
    β * graphField torusNbr J h z.1 z.2
  let S := insert (0:ℝ) (Finset.univ.image u)
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image S id ⟨0,Finset.mem_insert_self _ _⟩
  refine ⟨m, fun i x => ?_⟩
  have hr : m ≤ β * graphField torusNbr J h i x := hm (u (i,x))
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ _)))
  refine (isingProb_mono zero_le_one hr).trans_eq ?_
  rw [torusProb,isingProb,isingProb,isingRate,isingRate]
  ring_nf

variable (I : Finset (TorusSite d L))

def lower (m : ℝ) := frozenProb 0 m 1 I (fun _ => false)

theorem common_refresh (hl : 3 ≤ L) :
    ∃ (c m : ℝ) (s : Finset ℝ), 0 < c ∧ c ≤ 1 ∧
      (∀ z ∈ s, z ∈ Set.Icc (0:ℝ) 1) ∧ 1 ∈ s ∧
      (∀ τ i x, frozenProb J h β I τ i x ∈ s) ∧
      Tendsto (topMass (lower I m) s (fun _ => false)) atTop (𝓝 c) ∧
      (∀ (n : ℕ) (a : Fin n → Toss ↥I s),
        heatRun (lower I m) s a (fun _ => false) = (fun _ => true) →
        ∀ τ x, heatRun (frozenProb J h β I τ) s a x = (fun _ => true)) ∧
      (∀ τ x, c ≤ frozenKernel J h β I τ 1 x (fun _ => true)) := by
  obtain ⟨m,hm⟩ := common_field J h β d L
  let q := lower I m
  let p := frozenProb J h β I
  let s := heatThresholds q ∪ Finset.univ.biUnion (fun τ => heatThresholds (p τ))
  have hs : ∀ z ∈ s, z ∈ Set.Icc (0:ℝ) 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact heatThresholds_bounds q (frozenProb_mem _ _ _ _ _) z hz
    obtain ⟨τ,_,hτ⟩ := Finset.mem_biUnion.mp hz
    exact heatThresholds_bounds (p τ) (frozenProb_mem _ _ _ _ _) z hτ
  have h1 : 1 ∈ s := Finset.mem_union_left _ (heatThresholds_one q)
  have hq : ∀ i x, q i x ∈ s := fun i x => Finset.mem_union_left _ (heatThresholds_mem q i x)
  have hp : ∀ τ i x, p τ i x ∈ s := fun τ i x => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ _, heatThresholds_mem (p τ) i x⟩)
  have he (τ) : ∀ i x y, q i y ≤ p τ i x := by
    intro i x y
    change torusProb 0 m 1 i.val _ ≤ torusProb J h β i.val _
    rw [torusProb,graphField,zero_mul,zero_add]
    exact hm _ _
  have ht := topMass_limit q s hs h1 hq (fun _ => false)
  refine ⟨frozenKernel 0 m 1 I (fun _ => false) 1 (fun _ => false) (fun _ => true),m,s,
    frozenKernel_pos hl _ _ _ _ _ 1 zero_lt_one _ _,
    (frozenKernel_mem _ _ _ _ _ 1 zero_le_one _ _).2,hs,h1,hp,ht,
    fun _ a h τ x => dominates _ _ (he τ) s a x h,fun τ x => ?_⟩
  exact le_of_tendsto_of_tendsto ht (topMass_limit _ s hs h1 (hp τ) x)
    (topMass_le _ _ (he τ) s hs h1 x)

theorem atom_bound (hl : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ τ x, c ≤ frozenKernel J h β I τ 1 x (fun _ => true) := by
  obtain ⟨c,_,_,hc,h1,_,_,_,_,_,h⟩ := common_refresh J h β I hl
  exact ⟨c,hc,h1,h⟩

end
end IsingStability.Stopped.Censor

