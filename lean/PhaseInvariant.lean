import PhaseWeak

/-!
# Identification of stationary cube laws

For the actual lattice rates, hold every site outside the cube fixed at
the chosen spin. Identify the two invariant probabilities appearing
in MO (3.1) with the finite-volume Gibbs laws of the static bound.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d r : ℕ}

def cubePatch (a : Bool) (σ : Spin ↥(phaseCube d r)) : Spin (PhaseSite d) :=
  Function.extend (fun x : ↥(phaseCube d r) => phaseEmbed x.val) σ (fun _ => a)

theorem cubePatch_inside (a : Bool) (σ : Spin ↥(phaseCube d r)) (x : ↥(phaseCube d r)) :
    cubePatch a σ (phaseEmbed x.val) = σ x := by
  have hi : Function.Injective (fun x : ↥(phaseCube d r) => phaseEmbed x.val) :=
    fun _ _ he => Subtype.ext (phaseEmbed_injective d r he)
  exact hi.extend_apply _ _ _

theorem cubePatch_outside (a : Bool) (σ : Spin ↥(phaseCube d r)) (y : PhaseSite d)
    (hy : ¬ ∀ j, |y j| ≤ (r:ℤ)) : cubePatch a σ y = a := by
  have hn : y ∉ Set.range (fun x : ↥(phaseCube d r) => phaseEmbed x.val) := by
    rw [phaseEmbed_range]
    exact hy
  exact Function.extend_apply' _ _ _ hn

theorem cubePatch_embed (a : Bool) (σ : Spin ↥(phaseCube d r)) (x : PhaseBox d r) :
    cubePatch a σ (phaseEmbed x) =
      supportPatch (fun k => k ∈ phaseCube d r) (fun _ => a) σ x := by
  by_cases h : x ∈ phaseCube d r
  · rw [supportPatch_pos _ _ _ _ h]
    exact cubePatch_inside _ _ ⟨x,h⟩
  · rw [supportPatch_neg _ _ _ _ h]
    apply cubePatch_outside
    intro he
    have hx : phaseEmbed x ∈ Set.range (fun v : ↥(phaseCube d r) => phaseEmbed v.val) := by
      rw [phaseEmbed_range]
      exact he
    obtain ⟨v,hv⟩ := hx
    exact h ((phaseEmbed_injective d r hv) ▸ v.property)

def cubeProb (J h β : ℝ) (a : Bool) (x : ↥(phaseCube d r)) (σ : Spin ↥(phaseCube d r)) : ℝ :=
  phaseReset J h β (phaseEmbed x.val) (cubePatch a σ) true

theorem cubeProb_frozen (J h β : ℝ) (a : Bool) :
    cubeProb J h β (d := d) (r := r) a =
      frozenProb J h β (phaseCube d r) (fun _ => a) := by
  funext x σ
  rw [cubeProb,← phaseReset_cube]
  apply phaseReset_local
  intro k
  rw [← phaseEmbed_move,phaseRead_embed,cubePatch_embed]

def CubeInvariant (J h β : ℝ) (a : Bool) (ρ : Spin ↥(phaseCube d r) → ℝ) : Prop :=
  (∀ σ, 0 ≤ ρ σ) ∧ ∑ σ, ρ σ = 1 ∧
    ∀ t : ℝ, 0 ≤ t → ∀ f,
      ∑ σ, ρ σ * evolveAt (heatQ (cubeProb J h β a)) t f σ = ∑ σ, ρ σ * f σ

theorem cube_invariant_iff (J h β : ℝ) (a : Bool) (ρ : Spin ↥(phaseCube d r) → ℝ) :
    CubeInvariant J h β a ρ ↔ ρ = frozenGibbs J h β (phaseCube d r) (fun _ => a) := by
  unfold CubeInvariant
  rw [cubeProb_frozen]
  constructor
  · rintro ⟨_,hn,hs⟩
    exact frozenGibbs_unique J h β _ _ (by omega) ρ hn hs
  · rintro rfl
    exact ⟨frozenGibbs_nonneg _ _ _ _ _,frozenGibbs_sum _ _ _ _ _,
      fun t _ => frozenGibbs_stationary (by omega) _ _ _ _ _ t⟩

def MOWeakMixing (d : ℕ) (J h β : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (r : ℕ) (p m : Spin ↥(phaseCube d r) → ℝ),
    CubeInvariant J h β true p → CubeInvariant J h β false m →
    (∑ x, p x * spinSign (x (phaseOrigin d r))) - (∑ x, m x * spinSign (x (phaseOrigin d r))) ≤
      C * Real.exp (-c*(2*(r:ℝ)+1))

theorem mo_weak_iff_gibbs (d : ℕ) (J h β : ℝ) :
    MOWeakMixing d J h β ↔ CubeWeakMixing d J h β := by
  constructor
  · rintro ⟨C,c,hC,hc,hb⟩
    exact ⟨C,c,hC,hc,fun r => hb r _ _ ((cube_invariant_iff _ _ _ _ _).mpr rfl)
      ((cube_invariant_iff _ _ _ _ _).mpr rfl)⟩
  · rintro ⟨C,c,hC,hc,hb⟩
    refine ⟨C,c,hC,hc,fun r p m hp hm => ?_⟩
    rw [(cube_invariant_iff _ _ _ _ _).mp hp,(cube_invariant_iff _ _ _ _ _).mp hm]
    exact hb r

end
end IsingStability.Stopped
