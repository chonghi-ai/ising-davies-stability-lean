import TossOperators
import BranchProduct
import ProductLimit
import WordLaw

/-!
# The averaged operator of the stopped process

The sum is over all finite words and includes all unmatched site choices.
The product limit is in the operator norm on the whole survivor array.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

variable {C S W I V : Type} [Fintype C] [Fintype S] [Fintype W]
    (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (ψ : I ↪ V) (s : Finset ℝ) (D : (S → Block W) →ₗ[ℝ] (S → Block W))

def gammaWord (δ : ℝ) {k : ℕ} (a : Fin k → Toss V s) : SurvivorOp C S W :=
  branchProduct (coupledStep p put ψ s D δ) a

theorem gammaWord_zero (δ : ℝ) (a : Fin 0 → Toss V s) :
    gammaWord p put ψ s D δ a = 1 := branchProduct_zero _ _

/-- Appending a letter first evolves the current state by the common flow,
then routes the mark. No implicit order convention for products is needed. -/
theorem gammaWord_snoc (δ : ℝ) {k : ℕ} (a : Fin k → Toss V s) (t : Toss V s)
    (y : Good C S → Block W) :
    decodeB (gammaWord p put ψ s D δ (Fin.snoc a t) (encodeB y)) =
      routedGain p put ψ s t (blockFlow (liftCore (C × C) D) δ
        (decodeB (gammaWord p put ψ s D δ a (encodeB y)))) := by
  unfold gammaWord
  rw [branchProduct_snoc]
  rfl

theorem gammaWord_valid [DecidableEq S] (H : EndBlock (S × W)) (hg : IsGKLS H)
    (δ : ℝ) (hδ : 0 ≤ δ) {k : ℕ} (a : Fin k → Toss V s)
    (y : Good C S → Block W) (hy : ∀ i, psd (y i)) :
    let z := decodeB (gammaWord p put ψ s (restrictedGen H) δ a (encodeB y))
    (∀ i, psd (z i)) ∧ (∑ i, matrixTrace W (z i)).re ≤ (∑ i, matrixTrace W (y i)).re :=
  branchProduct_valid _ (coupledStep_valid p put ψ s H hg δ hδ) a y hy

variable [Fintype I] [Fintype V]
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (hp : ∀ i x, p i x ∈ s)

/-- For fixed n the time step used in the entire word is T/n. -/
def meanGamma (T : ℝ) (n : ℕ) : SurvivorOp C S W :=
  ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a • gammaWord p put ψ s D (T/n) a

include hs h1 hp in
theorem meanGamma_eq (T : ℝ) (n : ℕ) :
    meanGamma p put ψ s D T n =
      ((1 + (T/n) • refreshOp p put) *
        NormedSpace.exp ((T/n) • blockCLM (liftCore (C × C) D)))^n := by
  unfold meanGamma gammaWord
  rw [branchProduct_mean, coupledStep_mean p put ψ s D hs h1 hp]

include hs h1 hp in
theorem gamma_prefix_mean (δ : ℝ) {k n : ℕ} (h : k ≤ n) :
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s δ) a •
      gammaWord p put ψ s D δ (fun i => a (Fin.castLE h i))) =
      ((1 + δ • refreshOp p put) *
        NormedSpace.exp (δ • blockCLM (liftCore (C × C) D)))^k := by
  rw [word_prefix_law _ (tossMass_total V s hs h1 δ) h
    (fun a => gammaWord p put ψ s D δ a)]
  unfold gammaWord
  rw [branchProduct_mean, coupledStep_mean p put ψ s D hs h1 hp]

include hs h1 hp in
theorem meanGamma_limit (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (meanGamma p put ψ s D T) atTop
      (nhds (NormedSpace.exp (T • blockCLM (killedGen p put D)))) := by
  rw [← refresh_add_common, funext (meanGamma_eq p put ψ s D hs h1 hp T)]
  exact split_limit _ _ T hT

include hs h1 hp in
theorem meanGamma_apply_limit (T : ℝ) (hT : 0 ≤ T) (y : Good C S → Block W) :
    Tendsto (fun n => meanGamma p put ψ s D T n (encodeB y)) atTop
      (nhds (encodeB (blockFlow (killedGen p put D) T y))) := by
  have he : Continuous (fun A : SurvivorOp C S W => A (encodeB y)) :=
    continuous_id.clm_apply continuous_const
  exact he.continuousAt.tendsto.comp (meanGamma_limit p put ψ s D hs h1 hp T hT)

end
end IsingStability.Stopped
