import FrozenTV

/-!
# Field sectors of a frozen heat-bath chain

The chain and its invariant law depend on the exterior only through
the vector of neighbour sums. For an active region each sum uses just
the spins on its boundary. In particular the ambient-spin maximum in
frozenWorst agrees with a maximum over boundary assignments alone.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem spin_flip_const {V : Type} [Fintype V] [DecidableEq V] (f : Spin V → ℝ)
    (hf : ∀ i x, f (fullFlip i x) = f x) (x y : Spin V) : f x = f y := by
  have h (s : Finset V) (z : Spin V) (hz : ∀ j, j ∉ s → z j = y j) : f z = f y := by
    induction s using Finset.induction_on generalizing z with
    | empty => rw [show z = y from funext fun j => hz j (Finset.notMem_empty j)]
    | @insert i s _ ih =>
      by_cases hi : z i = y i
      · apply ih
        intro j hj
        by_cases he : j = i
        · rwa [he]
        exact hz j (by simp [he,hj])
      rw [← hf i z]
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        change Function.update z i (!(z i)) i = y i
        rw [Function.update_self]
        cases ha : z i <;> cases hb : y i <;> simp_all only [Bool.not_false, Bool.not_true,
          not_true_eq_false]
      rw [show fullFlip i z j = z j from Function.update_of_ne he _ _]
      exact hz j (by simp [he,hj])
  exact h Finset.univ x fun j hj => False.elim (hj (Finset.mem_univ j))

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L))
    (τ υ : Spin (TorusSite d L))

def frozenField (i : ↥I) : ℝ := ∑ j ∈ torusNbr i.val \ I, spinSign (τ j)

theorem frozenField_active (A : Finset (TorusSite d L)) (i : ↥(activeSites A)) :
    frozenField (activeSites A) τ i =
      ∑ j ∈ torusNbr i.val ∩ (A \ activeSites A), spinSign (τ j) := by
  have he : torusNbr i.val \ activeSites A = torusNbr i.val ∩ (A \ activeSites A) := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hk => ⟨hk.1, ((mem_activeSites A i.val).mp i.property)
      (Finset.mem_insert_of_mem hk.1), hk.2⟩,fun hk => ⟨hk.1,hk.2.2⟩⟩
  rw [frozenField,he]

theorem frozenField_of_boundary (A : Finset (TorusSite d L))
    (hb : ∀ j ∈ A \ activeSites A, τ j = υ j) :
    frozenField (activeSites A) τ = frozenField (activeSites A) υ := by
  funext i
  rw [frozenField_active, frozenField_active]
  exact Finset.sum_congr rfl fun j hj => congrArg spinSign (hb j (Finset.mem_inter.mp hj).2)

variable (hf : frozenField I τ = frozenField I υ)
include hf

theorem frozen_graphField_eq (i : ↥I) (x : Spin ↥I) :
    graphField torusNbr J h i.val (supportPatch (fun k => k ∈ I) τ x) =
    graphField torusNbr J h i.val (supportPatch (fun k => k ∈ I) υ x) := by
  unfold graphField
  congr 2
  rw [← (torusNbr i.val).sum_inter_add_sum_sdiff I,
    ← (torusNbr i.val).sum_inter_add_sum_sdiff I (fun j =>
      spinSign (supportPatch (fun k => k ∈ I) υ x j))]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_) ?_
  · have hj' := (Finset.mem_inter.mp hj).2
    rw [supportPatch_pos _ _ _ _ hj', supportPatch_pos _ _ _ _ hj']
  · have he (σ : Spin (TorusSite d L)) :
        (∑ j ∈ torusNbr i.val \ I, spinSign (supportPatch (fun k => k ∈ I) σ x j)) =
          frozenField I σ i :=
      Finset.sum_congr rfl fun j hj =>
        congrArg spinSign (supportPatch_neg _ _ _ _ (Finset.mem_sdiff.mp hj).2)
    rw [he,he,hf]

theorem frozenProb_of_field :
    frozenProb J h β I τ = frozenProb J h β I υ := by
  funext i x
  exact congrArg (isingProb β) (frozen_graphField_eq J h I τ υ hf i x)

theorem frozenKernel_of_field :
    frozenKernel J h β I τ = frozenKernel J h β I υ := by
  unfold frozenKernel
  rw [frozenProb_of_field J h β I τ υ hf]

theorem frozenEnergy_shift (hl : 3 ≤ L) (x y : Spin ↥I) :
    frozenEnergy J h I τ x - frozenEnergy J h I υ x =
    frozenEnergy J h I τ y - frozenEnergy J h I υ y := by
  refine spin_flip_const (fun z => frozenEnergy J h I τ z - frozenEnergy J h I υ z) ?_ x y
  intro i z
  have he : torusLoss J h i.val (supportPatch (fun k => k ∈ I) τ z) =
      torusLoss J h i.val (supportPatch (fun k => k ∈ I) υ z) := by
    rw [torusLoss,torusLoss,frozen_graphField_eq J h I τ υ hf i z,
      supportPatch_pos _ _ _ _ i.property, supportPatch_pos _ _ _ _ i.property]
  rw [torusLoss_eq_energy_diff hl,torusLoss_eq_energy_diff hl] at he
  simp only [frozenEnergy, frozenPatch_flip]
  linarith only [he]

theorem frozenGibbs_of_field (hl : 3 ≤ L) :
    frozenGibbs J h β I τ = frozenGibbs J h β I υ := by
  let y : Spin ↥I := fun _ => false
  let a := -β * (frozenEnergy J h I τ y - frozenEnergy J h I υ y)
  have he (x : Spin ↥I) : Real.exp (-β * frozenEnergy J h I τ x) =
      Real.exp a * Real.exp (-β * frozenEnergy J h I υ x) := by
    rw [← Real.exp_add]
    apply congrArg Real.exp
    unfold a
    rw [← frozenEnergy_shift J h I τ υ hf hl x y]
    ring
  funext x
  simp only [frozenGibbs, frozenPartition, he, ← Finset.mul_sum,
    mul_div_mul_left _ _ (Real.exp_pos a).ne']

theorem frozenTV_of_field (hl : 3 ≤ L) :
    frozenTV J h β I τ = frozenTV J h β I υ := by
  unfold frozenTV
  rw [frozenKernel_of_field J h β I τ υ hf, frozenGibbs_of_field J h β I τ υ hf hl]

omit hf in
theorem frozenTV_of_boundary (hl : 3 ≤ L) (A : Finset (TorusSite d L))
    (hb : ∀ j ∈ A \ activeSites A, τ j = υ j) :
    frozenTV J h β (activeSites A) τ = frozenTV J h β (activeSites A) υ :=
  frozenTV_of_field J h β _ τ υ (frozenField_of_boundary τ υ A hb) hl

omit hf in
theorem frozenWorst_boundary (hl : 3 ≤ L) (A : Finset (TorusSite d L)) (t : ℝ) :
    frozenWorst J h β A t =
      Finset.univ.sup' Finset.univ_nonempty (fun u : Spin ↥(A \ activeSites A) =>
        Finset.univ.sup' Finset.univ_nonempty (frozenTV J h β (activeSites A)
          (supportPatch (fun j => j ∈ A \ activeSites A) (fun _ => false) u) t)) := by
  apply le_antisymm
  · apply frozenWorst_le
    intro σ x
    let u : Spin ↥(A \ activeSites A) := fun j => σ j.val
    let v := supportPatch (fun j => j ∈ A \ activeSites A) (fun _ => false) u
    have hv : ∀ j ∈ A \ activeSites A, σ j = v j :=
      fun j hj => (supportPatch_pos _ _ u j hj).symm
    rw [frozenTV_of_boundary J h β σ v hl A hv]
    exact (Finset.le_sup' (frozenTV J h β (activeSites A) v t) (Finset.mem_univ x)).trans
      (Finset.le_sup' (fun w : Spin ↥(A \ activeSites A) =>
        Finset.univ.sup' Finset.univ_nonempty (frozenTV J h β (activeSites A)
          (supportPatch (fun j => j ∈ A \ activeSites A) (fun _ => false) w) t)) (Finset.mem_univ u))
  · exact (Finset.sup'_le_iff _ _).mpr fun _ _ => (Finset.sup'_le_iff _ _).mpr fun x _ =>
      frozenTV_le_worst J h β _ A t x

end
end IsingStability.Stopped

