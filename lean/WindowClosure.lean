import WindowClosureSum

/-!
# Closedness of a fixed clock-window law under pointwise convergence

Nonnegativity and the word marginals pass through finite sums. A positive
limit atom has a positive approximating atom, giving its legal history.
The limiting joint law has total mass one by its fixed marginals.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

section General

variable {A : Type} [Fintype A] [DecidableEq A] {s : Finset ℝ}
    {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {x : A} {t y : ℝ}
    {q : ℕ → ClockJoint A s} {Q : ClockJoint A s}

theorem clockJointMass_one (x : A) (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ s) (hn : ∀ n u m U, 0 ≤ Q n u m U) (hm : ClockMarginals s t Q) :
    HasSum (clockJointMass s Q) 1 := by
  have : Nonempty A := ⟨x⟩
  exact (clockAtom_hasSum s (clockJointMass s Q) (fun _ => hn _ _ _ _) 1).mpr
    (clockJoint_normalized s Q t hm hs h1)

theorem windowWitness_of_tendsto (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ s) (hq : ∀ᶠ i in atTop, WindowWitness s p depth k x t y (q i))
    (hl : ∀ n u m U, Tendsto (fun i => q i n u m U) atTop (𝓝 (Q n u m U))) :
    WindowWitness s p depth k x t y Q := by
  have hn (n u m U) : 0 ≤ Q n u m U :=
    ge_of_tendsto (hl n u m U) (hq.mono fun _ h => h.1 n u m U)
  have hm : ClockMarginals s t Q := by
    apply (clockMarginals_iff _ _ _).mpr
    intro n u m
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum Finset.univ (fun U _ => hl n u m U)) tendsto_const_nhds
      (hq.mono fun i h => (clockMarginals_iff s (q i) t).mp h.2.1 n u m)
  refine ⟨hn,hm,?_,?_⟩
  · intro n u m U hpos
    obtain ⟨i,hi,hU⟩ := (hq.and ((hl n u m U).eventually (lt_mem_nhds hpos))).exists
    exact hi.2.2.1 n u m U hU
  · let w : ClockAtom A s → ℝ := fun z => terminalEvent x z.2
    have hw (z : ClockAtom A s) := terminalEvent_bounds x z.2
    have hprob := clockJointMass_one x hs h1 hn hm
    have hlim (z : ClockAtom A s) :
        Tendsto (fun i => clockJointMass s (q i) z) atTop (𝓝 (clockJointMass s Q z)) :=
      hl _ _ _ _
    apply (clockAtom_hasSum s (fun z => clockJointMass s Q z * w z)
      (fun z => mul_nonneg (hn _ _ _ _) (hw z).1) _).mp
    refine limit_discrete_test w hw ?_ hlim tendsto_const_nhds hprob
    refine hq.mono fun i hi => ⟨fun _ => hi.1 _ _ _ _,clockJointMass_one x hs h1 hi.1 hi.2.1,?_⟩
    exact (clockAtom_hasSum s (fun z => clockJointMass s (q i) z * w z)
      (fun z => mul_nonneg (hi.1 _ _ _ _) (hw z).1) _).mpr hi.2.2.2

end General

variable {d R : ℕ} {J h β t y : ℝ}
    {q : ℕ → ClockJoint (ClockCube d R) (clockBins d J h β)}
    {Q : ClockJoint (ClockCube d R) (clockBins d J h β)}

theorem cubeWitness_of_tendsto (hq : ∀ᶠ i in atTop, CubeWitness d R J h β t y (q i))
    (hl : ∀ n u m U, Tendsto (fun i => q i n u m U) atTop (𝓝 (Q n u m U))) :
    CubeWitness d R J h β t y Q :=
  windowWitness_of_tendsto (clockBins_bounds d J h β) (heatThresholds_one _) hq hl

theorem cubeWitness_bound (hq : CubeWitness d R J h β t y Q) (n : ℕ)
    (u : Fin n → ClockCube d R) (m : Fin n → ↥(clockBins d J h β))
    (U : Bool → Spin (ClockCube d R)) : Q n u m U ∈ Set.Icc (0:ℝ) 1 := by
  have hprob := clockJointMass_one (clockCentre d R) (clockBins_bounds d J h β)
    (heatThresholds_one _) hq.1 hq.2.1
  exact ⟨hq.1 _ _ _ _, le_hasSum hprob ⟨⟨n,u,m⟩,U⟩ (fun _ _ => hq.1 _ _ _ _)⟩

end
end IsingStability.Stopped
