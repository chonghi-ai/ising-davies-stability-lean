import CoupledWords
import ComparisonLaw
import StoppedPositive

/-!
# Lemma 4.6, finite approximation and mass balance

Both experiments have the same word type and the same product law. The
classical observable is evaluated at an arbitrary site of the comparison
torus. The continuous identity is stated for all complex arrays.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

/-- Complete conclusions with every quantifier exposed. The first field
permits signed algebraic sums on the finitely many inadmissible grids.
All sufficiently large n give genuine probability laws. -/
structure FiniteApproximation {C S I W V : Type}
    [Fintype C] [Fintype S] [Fintype I] [Fintype W] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (ψ : I ↪ V) (s : Finset ℝ) (D : (S → Block W) →ₗ[ℝ] (S → Block W))
    (q : V → Spin V → ℝ) (T u : ℝ) : Prop where
  law : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (Fintype.card V:ℝ) * (T/n) ≤ 1 ∧
    (∀ a : Fin n → Toss V s, 0 ≤ wordMass (tossMass V s (T/n)) a) ∧
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a) = 1
  operator_limit : Tendsto (meanGamma p put ψ s D T) atTop
    (nhds (NormedSpace.exp (T • blockCLM (killedGen p put D))))
  classical_limit : ∀ x : V, Tendsto (disagreement q s T x) atTop (nhds u)
  branch : ∀ δ : ℝ, 0 ≤ δ → ∀ (k : ℕ) (a : Fin k → Toss V s)
    (y : Good C S → Block W), (∀ i, psd (y i)) →
    let z := decodeB (gammaWord p put ψ s D δ a (encodeB y))
    (∀ i, psd (z i)) ∧ (∑ i, matrixTrace W (z i)).re ≤ (∑ i, matrixTrace W (y i)).re
  survivor : ∀ t : ℝ, 0 ≤ t → ∀ y : Good C S → Block W, (∀ i, psd (y i)) →
    let z := blockFlow (killedGen p put D) t y
    (∀ i, psd (z i)) ∧ (∑ i, matrixTrace W (z i)).re ≤ (∑ i, matrixTrace W (y i)).re
  mass : ∀ t : ℝ, 0 ≤ t → ∀ y : Good C S → Block W,
    taggedIntegral t (fun r => ∑ e, matrixTrace W
      (exitMap p put D (blockFlow (killedGen p put D) r y) e)) =
      (∑ i, matrixTrace W (y i)) - ∑ i, matrixTrace W (blockFlow (killedGen p put D) t y i)

section Graph
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
    [DecidableEq C] [DecidableEq S] [DecidableEq E] {d b : ℕ}

/-- The two limits need only an injection and the coverage of the ball
thresholds by the comparison mark law. Both are proved below on the torus. -/
theorem finite_approximation_and_mass_balance (g : ShellGraph C S E)
    (hb : 3 ≤ b) (ψ : Inner g ↪ TorusSite d b)
    (J h β κ : ℝ) (K : EndBlock (Spin E)) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) (hK : IsGKLS K) (T : ℝ) (hT : 0 ≤ T)
    (hp : ∀ i y, pBall g J h β i y ∈
      heatThresholds (torusProb (d := d) (b := b) J h β)) :
    let q := torusProb (d := d) (b := b) J h β
    FiniteApproximation (pBall g J h β) (fun i => writeSpin i.val)
      ψ (heatThresholds q) (commonD g J h β κ K) q T (uTorus d b hb J h β T) := by
  let q := torusProb (d := d) (b := b) J h β
  have hs := heatThresholds_bounds q (torusProb_mem J h β)
  have h1 := heatThresholds_one q
  have hg := common_gkls g J h β κ K hk hK
  constructor
  · exact eventual_word_law _ _ hs h1 T hT
  · exact meanGamma_limit _ _ _ _ _ hs h1 hp T hT
  · exact torus_disagreement_limit hb J h β T hJ hβ hT
  · intro δ hδ k a y hy
    exact gammaWord_valid _ _ _ _ _ hg δ hδ a y hy
  · intro t ht y hy
    exact ⟨survivorFlow_pos g J h β κ K hk hK ht y hy,
      killedFlow_trace_le (pBall g J h β) (fun i => writeSpin i.val) _
        (pBall_mem g J h β) hg y hy ht⟩
  · intro t ht y
    exact (exit_mass_hasIntegral (pBall g J h β) (fun i => writeSpin i.val) _
      (common_trace g J h β κ K hk hK) y ht).integral_eq ht

end Graph

/-- The manuscript instance with independently chosen side lengths.
All maps and the mark law are constructed from the physical data. -/
theorem torus_finite_approximation_and_mass_balance {d L b : ℕ}
    (j : TorusSite d L) (R : ℕ) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) :
    let g := torusShell d L (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let ψ := comparisonEmbedding (by omega) j R hl hb
    let q := torusProb (d := d) (b := b) J h β
    FiniteApproximation (pBall g J h β) (fun i => writeSpin i.val)
      ψ (heatThresholds q) (commonD g J h β κ B) q T (uTorus d b (by omega) J h β T) := by
  have hL : 3 ≤ L := by omega
  exact finite_approximation_and_mass_balance (torusShell d L hL j R) (by omega : 3 ≤ b)
    (comparisonEmbedding hL j R hl hb) J h β κ _ hJ hβ hk
    (cutPerturbation_gkls (torusDepth j) R P K ε he hK) T hT
    (ballThresholds_mem hL j R hl hb J h β)

end
end IsingStability.Stopped
