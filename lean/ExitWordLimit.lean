import DiscrepancyLimit

/-!
# From lost mass on finite words to the integrated exit trace

Take the continuous real part of the block trace after averaging.
Normalization of the product weights converts the constant one in the
loss to a single constant. No positivity is needed in this limit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter
noncomputable section

variable {C S W E V : Type} [DecidableEq C] [DecidableEq S] [Fintype C] [Fintype S]
    [Fintype W] [Fintype V] (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W))
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i x, pBall g J h β i x ∈ s)

include hs h1 in
theorem pathRun_loss_mean (T : ℝ) (n : ℕ) (y : LiveBlocks C S W) :
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
      (1 - (∑ z, matrixTrace W (pathRun g ψ s J h β H (T/n) a y z)).re)) =
    1 - (blockTraceCLM (Live C S) W (meanGamma (pBall g J h β) (fun i => writeSpin i.val)
      (innerMap g ψ) s (restrictedGen H) T n (encodeB y))).re := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib,
    wordMass_total _ (tossMass_total V s hs h1 _) n]
  congr 1
  let L := (Complex.reCLM.comp (blockTraceCLM (Live C S) W)).comp
    (ContinuousLinearMap.apply ℝ (BVec (Live C S) W) (encodeB y))
  change _ = L (meanGamma _ _ _ _ _ _ _)
  rw [meanGamma, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  rfl

include hs h1 hp in
theorem pathRun_loss_limit (T : ℝ) (hT : 0 ≤ T) (y : LiveBlocks C S W) :
    Tendsto (fun n : ℕ => ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
      (1 - (∑ z, matrixTrace W (pathRun g ψ s J h β H (T/n) a y z)).re)) atTop
      (nhds (1 - (∑ z, matrixTrace W (blockFlow (killedGen (pBall g J h β)
        (fun i => writeSpin i.val) (restrictedGen H)) T y z)).re)) := by
  simp only [pathRun_loss_mean g ψ s J h β H hs h1 T]
  have hl := meanGamma_apply_limit (pBall g J h β) (fun i => writeSpin i.val)
    (innerMap g ψ) s (restrictedGen H) hs h1 hp T hT y
  have hc : Continuous (fun u => 1 - (blockTraceCLM (Live C S) W u).re) :=
    continuous_const.sub (Complex.continuous_re.comp (blockTraceCLM _ _).continuous)
  exact hc.continuousAt.tendsto.comp hl

include hs h1 hp in
theorem pathRun_exit_limit (T : ℝ) (hT : 0 ≤ T) (y : LiveBlocks C S W)
    (hy : (∑ z, matrixTrace W (y z)) = 1)
    (hD : ∀ z, ∑ u, matrixTrace W (restrictedGen H z u) = 0) :
    let p := pBall g J h β
    let put := fun i : Inner g => writeSpin i.val
    let D := restrictedGen H
    Tendsto (fun n : ℕ => ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
      (1 - (∑ z, matrixTrace W (pathRun g ψ s J h β H (T/n) a y z)).re)) atTop
      (nhds (taggedIntegral T (fun r => ∑ e, matrixTrace W
        (exitMap p put D (blockFlow (killedGen p put D) r y) e))).re) := by
  intro p put D
  rw [(exit_mass_hasIntegral p put D hD y hT).integral_eq hT, hy,
      Complex.sub_re, Complex.one_re]
  exact pathRun_loss_limit g ψ s J h β H hs h1 hp T hT y

end
end IsingStability.Stopped
