import SpeedEvents
import ExitWordLimit
import PathIndicators

/-!
# Passing the indicator bounds to continuous time

Only sufficiently fine grids give probability laws. The real limsup
arguments below use both sides of the eventual probability bounds.
The classical comparison and the cone use the very same marked word.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter
open scoped Classical
noncomputable section

theorem eventFlag_not (P : Prop) : eventFlag (¬ P) = if P then 0 else 1 := by
  by_cases h : P <;> simp [eventFlag, h]

section Events

variable (V : Type) [Fintype V] (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (T : ℝ) (hT : 0 ≤ T) (P : ∀ n : ℕ, (Fin n → Toss V s) → Prop)

include hs h1 hT

theorem wordEvent_eventually_mem :
    ∀ᶠ n : ℕ in atTop, wordEvent (tossMass V s (T/n)) n (P n) ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hw := tossMass_nonneg V s hs (show 0 ≤ T/n by positivity) hn.2.1
  exact ⟨wordEvent_nonneg _ hw (P n),
    (wordEvent_mono _ hw (Q := fun _ => True) (P := P n) (fun _ _ => trivial)).trans
      (wordEvent_all _ (tossMass_total V s hs h1 _) n).le⟩

theorem wordEvent_limsup_le (B : ℝ)
    (hB : ∀ᶠ n : ℕ in atTop, wordEvent (tossMass V s (T/n)) n (P n) ≤ B) :
    limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n (P n)) atTop ≤ B := by
  have h := wordEvent_eventually_mem V s hs h1 T hT P
  exact limsup_le_of_le
    (isBoundedUnder_of_eventually_ge (h.mono (fun _ h' => h'.1))).isCoboundedUnder_le hB

theorem le_wordEvent_limsup {f : ℕ → ℝ} {b : ℝ} (hf : Tendsto f atTop (nhds b))
    (hle : ∀ᶠ n : ℕ in atTop, f n ≤ wordEvent (tossMass V s (T/n)) n (P n)) :
    b ≤ limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n (P n)) atTop := by
  have h := wordEvent_eventually_mem V s hs h1 T hT P
  exact hf.limsup_eq.ge.trans (limsup_le_limsup hle hf.isCoboundedUnder_le
    (isBoundedUnder_of_eventually_le (h.mono (fun _ h' => h'.2))))

end Events

variable {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W] [Fintype V]
    [DecidableEq C] [DecidableEq S]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (hH : IsGKLS H)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i x, pBall g J h β i x ∈ s)
    (T : ℝ) (hT : 0 ≤ T) (c : C) (η : Label C S) (ρ : Block W)
    (hρ : psd ρ) (htrace : matrixTrace W ρ = 1)

include hH hs h1 hp hT hρ htrace

/-- The first inequality of (4.11), for every site of the ball. -/
theorem discrepancy_le_infection_limsup (k : C ⊕ S) :
    discrepancyMass k (blockFlow (killedGen (pBall g J h β)
      (fun i => writeSpin i.val) (restrictedGen H)) T (initialBlocks c η ρ)) ≤
    limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n
      (fun a => k ∈ infection g ψ s a {.inl c})) atTop := by
  have hf := pathRun_discrepancy_limit g ψ s J h β H hs h1 hp T hT (initialBlocks c η ρ) k
  refine le_wordEvent_limsup V s hs h1 T hT _ hf ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (path_discrepancy_forward g ψ s J h β H (T/n) hH (by positivity) a c η ρ hρ htrace k)
    (hn.2.2.1 a)

/-- The integrated exit trace in (4.13) is bounded by the probability
limsup for forward infection reaching either shared layer. -/
theorem exit_le_infection_limsup :
    let p := pBall g J h β
    let put := fun i : Inner g => writeSpin i.val
    let D := restrictedGen H
    (taggedIntegral T (fun r => ∑ e, matrixTrace W
      (exitMap p put D (blockFlow (killedGen p put D) r (initialBlocks c η ρ)) e))).re ≤
    limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n
      (fun a => ¬ coreOnly (infection g ψ s a {.inl c}))) atTop := by
  intro p put D
  have hf := pathRun_exit_limit g ψ s J h β H hs h1 hp T hT (initialBlocks c η ρ)
    ((initialBlocks_trace c η ρ).trans htrace) (restrictedGen_trace H hH)
  refine le_wordEvent_limsup V s hs h1 T hT _ hf ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  unfold wordEvent
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hn.2.2.1 a)
  simp only [eventFlag_not]
  exact path_exit_indicator g ψ s J h β H (T/n) hH (by positivity) a c η ρ hρ htrace

variable [DecidableEq V] (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)

include hJ hβ hq in
/-- A bound for the cone event and a limit for the classical disagreement
give the sum in (4.12) without any independence of those events. -/
theorem discrepancy_le_cone_add (k : C) (B u : ℝ)
    (hB : ∀ᶠ n : ℕ in atTop, wordEvent (tossMass V s (T/n)) n
      (fun a => ¬ coreOnly (backCone g ψ s a {.inl k})) ≤ B)
    (hu : Tendsto (disagreement q s T (ψ (.inl k))) atTop (nhds u)) :
    discrepancyMass (.inl k) (blockFlow (killedGen (pBall g J h β)
      (fun i => writeSpin i.val) (restrictedGen H)) T (initialBlocks c η ρ)) ≤ B + u := by
  have hf := pathRun_discrepancy_limit g ψ s J h β H hs h1 hp T hT (initialBlocks c η ρ) (.inl k)
  refine le_of_tendsto_of_tendsto hf (tendsto_const_nhds.add hu) ?_
  filter_upwards [eventual_word_law V s hs h1 T hT, hB] with n hn he
  refine le_trans ?_ (add_le_add_left he (disagreement q s T (ψ (.inl k)) n))
  unfold wordEvent disagreement
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [smul_eq_mul, ← mul_add]
  simp only [eventFlag_not]
  exact mul_le_mul_of_nonneg_left
    (path_discrepancy_backward g ψ s J h β H (T/n) hH (by positivity) a c η ρ hρ htrace
      hJ hβ q hq k) (hn.2.2.1 a)

end
end IsingStability.Stopped
