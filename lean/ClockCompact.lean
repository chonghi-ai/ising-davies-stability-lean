import ProjectClockCube

/-!
# One subsequence for all records, terminal pairs and radii

Flattening the dependent index makes countability explicit. Pointwise
compactness alone says nothing about preservation of total mass.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

abbrev CubeLaws (d : ℕ) (J h β : ℝ) :=
  ∀ R, ClockJoint (ClockCube d R) (clockBins d J h β)

def CompatibleCubes (d : ℕ) (J h β t y : ℝ) (q : CubeLaws d J h β) : Prop :=
  (∀ R, CubeWitness d R J h β t y (q R)) ∧
  ∀ R S : ℕ, ∀ hRS : R ≤ S, projectJoint _ (clockInclude d hRS) (q S) = q R

def CompatibleClockInput (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ q, CompatibleCubes d J h β t (g t) q

theorem cube_laws_subsequence {d : ℕ} {J h β : ℝ} (q : ℕ → CubeLaws d J h β)
    (hb : ∀ i R n u m U, q i R n u m U ∈ Set.Icc (0:ℝ) 1) :
    ∃ (Q : CubeLaws d J h β) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ R n u m U, Tendsto (fun i => q (φ i) R n u m U) atTop (𝓝 (Q R n u m U)) := by
  let Z := Σ R, ClockAtom (ClockCube d R) (clockBins d J h β)
  let a : ℕ → Z → ℝ := fun i z => clockJointMass _ (q i z.1) z.2
  have hs : IsCompact {f : Z → ℝ | ∀ z, f z ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : Z => Set.Icc (0:ℝ) 1) (fun _ => isCompact_Icc)
  obtain ⟨b,_,φ,hφ,hb'⟩ := hs.tendsto_subseq (x:=a) (fun i z => hb i _ _ _ _ _)
  exact ⟨fun R n u m U => b ⟨R,⟨n,u,m⟩,U⟩,φ,hφ,
    fun R n u m U => tendsto_pi_nhds.mp hb' ⟨R,⟨n,u,m⟩,U⟩⟩

theorem compatible_to_site {d : ℕ} {J h β : ℝ} {g : ℝ → ℝ}
    (hg : CompatibleClockInput d J h β g) : SiteClockInput d J h β g := by
  intro t ht R _
  obtain ⟨q,hq,_⟩ := hg t ht
  exact (cubeWitness_iff d R J h β t _).mp ⟨q R,hq R⟩

end
end IsingStability.Stopped

