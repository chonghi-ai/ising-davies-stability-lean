import SpeedLayer

/-!
# Consequences for the two terms in Lemma 4.1

The bounds (4.11)–(4.13) use the original product weights, the same
initial discrepancy, and the actual continuous survivor and exit maps.
The sharpened estimates are recorded before passage to the theta tail.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

def halfLayer (R : ℕ) := (R+1)/2 - 1

theorem halfLayer_pos {R : ℕ} (hr : 4 ≤ R) : 0 < halfLayer R := by
  unfold halfLayer
  omega

theorem halfLayer_le {R r a : ℕ} (hr : r ≤ R/2) (ha : R ≤ r+a+1) : halfLayer R ≤ a := by
  unfold halfLayer
  omega

variable {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W] [Fintype V]
    [DecidableEq C] [DecidableEq S] {d : ℕ} {g : ShellGraph C S E}

def survivalMu (g : ShellGraph C S E) (J h β : ℝ) (H : EndBlock (Spin S × W))
    (T : ℝ) (y : LiveBlocks C S W) (k : C ⊕ S) : ℝ :=
  discrepancyMass k (blockFlow (killedGen (pBall g J h β)
    (fun i => writeSpin i.val) (restrictedGen H)) T y)

def integratedExit (g : ShellGraph C S E) (J h β : ℝ) (H : EndBlock (Spin S × W))
    (T : ℝ) (y : LiveBlocks C S W) : ℝ :=
  let p := pBall g J h β
  let put := fun i : Inner g => writeSpin i.val
  let D := restrictedGen H
  (taggedIntegral T (fun r => ∑ e, matrixTrace W
    (exitMap p put D (blockFlow (killedGen p put D) r y) e))).re

def infectionUpper (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (T : ℝ) (c : C) (k : C ⊕ S) : ℝ :=
  limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n
    (fun a => k ∈ infection g ψ s a {.inl c})) atTop

def layerUpper (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (T : ℝ) (c : C) : ℝ :=
  limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n
    (fun a => ¬ coreOnly (infection g ψ s a {.inl c}))) atTop

structure SpeedMassBounds (G : SpeedGeometry g (2*d)) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (J h β : ℝ) (H : EndBlock (Spin S × W))
    (T u : ℝ) (c : C) (y : LiveBlocks C S W) : Prop where
  point : ∀ k : C ⊕ S,
    survivalMu g J h β H T y k ≤ infectionUpper g ψ s T c k ∧
    infectionUpper g ψ s T c k ≤ speedTerm d (G.dist (.inl c) k) T ∧
    speedTerm d (G.dist (.inl c) k) T ≤ speedTheta d (G.dist (.inl c) k) T
  inner : ∀ k : C, G.dist (.inl c) (.inl k) ≤ g.R/2 →
    survivalMu g J h β H T y (.inl k) ≤ speedTerm d (halfLayer g.R) T / (↑(2*d):ℝ) + u ∧
    speedTerm d (halfLayer g.R) T / (↑(2*d):ℝ) + u ≤ speedTheta d (halfLayer g.R) T + u
  loss_limit : Tendsto (fun n : ℕ => ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
    (1 - (∑ z, matrixTrace W (pathRun g ψ s J h β H (T/n) a y z)).re)) atTop
      (nhds (integratedExit g J h β H T y))
  loss : integratedExit g J h β H T y ≤ layerUpper g ψ s T c ∧
    layerUpper g ψ s T c ≤ speedTerm d (g.R-1) T ∧
    speedTerm d (g.R-1) T ≤ speedTheta d (g.R-1) T

theorem speed_mass_bounds [DecidableEq V] (G : SpeedGeometry g (2*d)) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (J h β : ℝ) (H : EndBlock (Spin S × W)) (hH : IsGKLS H)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (hp : ∀ i x, pBall g J h β i x ∈ s)
    (hd : 0 < d) (T : ℝ) (hT : 0 ≤ T) (c : C) (η : Label C S) (ρ : Block W)
    (hρ : psd ρ) (htrace : matrixTrace W ρ = 1)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)
    (u : ℝ) (hu : ∀ v, Tendsto (disagreement q s T v) atTop (nhds u))
    (hr : 4 ≤ g.R) (hl : ∀ x z, g.R ≤ G.dist (.inl c) x + G.dist x (.inr z) + 1) :
    SpeedMassBounds G ψ s J h β H T u c (initialBlocks c η ρ) := by
  constructor
  · intro k
    exact ⟨discrepancy_le_infection_limsup g ψ s J h β H hH hs h1 hp T hT c η ρ hρ htrace k,
      infection_limsup_le G ψ s hs h1 hd T hT c k, speedTerm_le_theta d _ T hT⟩
  · intro k hk
    have he := cone_layer_eventually_le G ψ s hs h1 hd T hT k (halfLayer g.R)
      (halfLayer_pos hr) (fun z => halfLayer_le hk (hl (.inl k) z))
    refine ⟨discrepancy_le_cone_add g ψ s J h β H hH hs h1 hp T hT c η ρ hρ htrace
      hJ hβ q hq k _ u he (hu _),add_le_add ?_ le_rfl⟩
    have hD : (1:ℝ) ≤ (↑(2*d):ℝ) := by exact_mod_cast (show 1 ≤ 2*d by omega)
    exact (div_le_self (speedTerm_nonneg _ _ T hT) hD).trans (speedTerm_le_theta d _ T hT)
  · exact pathRun_exit_limit g ψ s J h β H hs h1 hp T hT (initialBlocks c η ρ)
      ((initialBlocks_trace c η ρ).trans htrace) (restrictedGen_trace H hH)
  · have hsep (z : S) : g.R - 1 ≤ G.dist (.inl c) (.inr z) := by
      have hz := hl (.inl c) z
      rw [G.zero, zero_add] at hz
      omega
    exact ⟨exit_le_infection_limsup g ψ s J h β H hH hs h1 hp T hT c η ρ hρ htrace,
      infection_layer_limsup_le G ψ s hs h1 hd T hT c _ hsep, speedTerm_le_theta d _ T hT⟩

end
end IsingStability.Stopped
