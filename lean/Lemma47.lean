import PathPrefixes

/-!
# Lemma 4.7, pathwise comparison

Quantify over a single realized word. In particular, no independence or
probability assumptions are used to compare the classical and coupled runs.
Every nonzero block is positive by the first field.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

structure PathwiseComparison {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq V]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ) (q : V → Spin V → ℝ)
    {n : ℕ} (a : Fin n → Toss V s) (c : C) (η : Label C S) (ρ : Block W) : Prop where
  positive : ∀ {m : ℕ} (hm : m ≤ n) (z : Live C S),
    psd (pathRun g ψ s J h β H δ (pathPrefix a hm) (initialBlocks c η ρ) z)
  discrepancies : ∀ {m : ℕ} (hm : m ≤ n) (z : Live C S),
    pathRun g ψ s J h β H δ (pathPrefix a hm) (initialBlocks c η ρ) z ≠ 0 →
    diffSites (incl z).1 (incl z).2 ⊆ infection g ψ s (pathPrefix a hm) {.inl c}
  no_loss : coreOnly (infection g ψ s a {.inl c}) → ∀ {m : ℕ} (hm : m ≤ n),
    (∑ z, matrixTrace W (pathRun g ψ s J h β H δ (pathPrefix a hm) (initialBlocks c η ρ) z)) = 1
  sandwich : ∀ k : C, coreOnly (backCone g ψ s a {.inl k}) →
    ∀ {m : ℕ} (hm : m ≤ n) (z : Live C S),
      pathRun g ψ s J h β H δ (pathPrefix a hm) (initialBlocks c η ρ) z ≠ 0 →
      pairBetween ψ (backCone g ψ s (pathSuffix a hm) {.inl k})
        (heatRun q s (pathPrefix a hm) (fun _ => false))
        (heatRun q s (pathPrefix a hm) (fun _ => true)) z
  agreement : ∀ k : C, coreOnly (backCone g ψ s a {.inl k}) →
    heatRun q s a (fun _ => true) (ψ (.inl k)) = heatRun q s a (fun _ => false) (ψ (.inl k)) →
    ∀ z : Live C S, pathRun g ψ s J h β H δ a (initialBlocks c η ρ) z ≠ 0 →
      bit (.inl k) (incl z).1 = bit (.inl k) (incl z).2

/-- Abstract form. The local heat-bath rule on the ball is computed from
the graph. The shared dynamics can be any finite GKLS generator. -/
theorem pathwise_comparison {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq V]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ) (q : V → Spin V → ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hH : IsGKLS H) (hδ : 0 ≤ δ)
    (hq : matchesBall g ψ (pBall g J h β) q)
    {n : ℕ} (a : Fin n → Toss V s) (c : C) (η : Label C S) (ρ : Block W)
    (hρ : psd ρ) (htrace : matrixTrace W ρ = 1) :
    PathwiseComparison g ψ s J h β H δ q a c η ρ where
  positive hm := pathRun_pos g ψ s J h β H δ hH hδ (pathPrefix a hm) _
    (initialBlocks_pos c η ρ hρ)
  discrepancies hm := infection_at_prefix g ψ s J h β H δ hδ a c η ρ hm
  no_loss hI := by
    intro m hm
    exact (trace_at_prefix g ψ s J h β H δ hδ a c η ρ hH hI hm).trans htrace
  sandwich k hK := by
    intro m hm
    exact sandwich_at_prefix g ψ s J h β H δ hδ a hJ hβ q hq
      {.inl k} hK hm (initialBlocks c η ρ)
  agreement k hK he := agree_on_good_cone g ψ s J h β H δ hδ a hJ hβ q hq k hK he
    (initialBlocks c η ρ)

/-- Actual comparison of two independently sized tori. The source of the
initial flip is the centre j. The finite mark set and the common operator
are the same as in the torus instance of Lemma 4.6. -/
theorem torus_pathwise_comparison {d L b : ℕ}
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (δ : ℝ) (hδ : 0 ≤ δ) {n : ℕ}
    (a : Fin n → Toss (TorusSite d b) (heatThresholds (torusProb (d := d) (b := b) J h β)))
    (η : Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R))
    (ρ : Block (Spin (ExteriorAt (torusDepth j) R))) (hρ : psd ρ)
    (htrace : matrixTrace _ ρ = 1) :
    let g := torusShell d L (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let ψ := comparisonBallEmbedding j R hb
    let q := torusProb (d := d) (b := b) J h β
    PathwiseComparison g ψ (heatThresholds q) J h β (commonOp g J h β κ B)
      δ q a (centerCore j R hr) η ρ := by
  have hL : 3 ≤ L := by omega
  let g := torusShell d L hL j R
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  exact pathwise_comparison g (comparisonBallEmbedding j R hb) _ J h β _
    δ _ hJ hβ (common_gkls g J h β κ _ hk hB) hδ
    (torus_matchesBall hL j R hl hb J h β) a (centerCore j R hr) η ρ hρ htrace

end
end IsingStability.Stopped
