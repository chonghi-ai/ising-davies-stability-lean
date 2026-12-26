import AppendixDifference
import RangeWeight
import MixingResult
import DaviesSupport

/-! # External input B.8 for commuting covers with a fixed margin -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


open scoped Classical

/-- A padded decomposition with one commuting reference term per site.
Additional labels have zero reference term. The strength uses full matrices. -/
structure LocalCover {V : Type} [Fintype V] [DecidableEq V] {A : Type} [Fintype A]
    (R : V → V → Prop) [∀ i, DecidablePred (R i)]
    (P : A → V → Prop) [∀ j, DecidablePred (P j)]
    (D E : V → EndBlock (Spin V)) (F : A → EndBlock (Spin V))
    (a r : ℕ) (T B S : ℝ) : Prop where
  refSite : ∀ i, ∃ K, IsGKLS K ∧ D i = onSupport (R i) K
  newSite : ∀ i, ∃ K, IsGKLS K ∧ E i = onSupport (R i) K
  extra : ∀ j, ∃ K, IsGKLS K ∧ F j = onSupport (P j) K
  covers : ∀ i, R i i
  size : ∀ i, (Finset.univ.filter (R i)).card ≤ a
  incidence : ∀ i, (Finset.univ.filter fun j => R j i).card ≤ a
  locality : ∀ j, (Finset.univ.filter (P j)).card ≤ r
  commute : ∀ i j, Commute (D i) (D j)
  bulk : ∀ i M, observableDual (D i) M = 0 → ∀ z, spinAd i z M = M
  relax : ∀ i, ∃ Q : EndBlock (Spin V),
    (∀ M, Tendsto (fun t => EntryFlow.flow (D i) t M) atTop (𝓝 (Q M))) ∧
    (∀ x ∈ diamondBall (flowLinear (D i) T - Q), x ≤ 1/2) ∧
    diamondSize (flowLinear (D i) T - Q) ≤ 1/2
  reference : StrengthBound R (fun j => traceSize (D j)) B
  target : ∀ i, (∑ j, if R j i then traceSize (E j) else 0) +
    (∑ j, if P j i then traceSize (F j) else 0) ≤ B
  change : ∀ i, (∑ j, if R j i then traceSize (E j - D j) else 0) +
    (∑ j, if P j i then traceSize (F j) else 0) ≤ S

/-- Corollary B.8 restricted to one commuting reference term per site.
The universal constants precede all finite volumes and all local terms.
This proposition is an external argument, never a new axiom. -/
def MRSCTInput : Prop :=
  ∀ (a r : ℕ) (T B S Δ : ℝ), 0 < a → a ≤ r → 0 < T → 0 ≤ B → 0 ≤ S → 0 < Δ →
    4*T*(a:ℝ)^2*r*S ≤ 1/2 - Δ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : Type) [Fintype A]
      (R : V → V → Prop) [∀ i, DecidablePred (R i)]
      (P : A → V → Prop) [∀ j, DecidablePred (P j)]
      (D E : V → EndBlock (Spin V)) (F : A → EndBlock (Spin V)),
       LocalCover R P D E F a r T B S →
       ExponentialMixing ((∑ i, E i) + ∑ j, F j) (C * Fintype.card V) c

theorem MRSCTInput.strict (ext : MRSCTInput) (a r : ℕ) (T B S : ℝ)
    (ha : 0 < a) (har : a ≤ r) (ht : 0 < T) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (h : 4*T*(a:ℝ)^2*r*S < 1/2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : Type) [Fintype A]
      (R : V → V → Prop) [∀ i, DecidablePred (R i)]
      (P : A → V → Prop) [∀ j, DecidablePred (P j)]
      (D E : V → EndBlock (Spin V)) (F : A → EndBlock (Spin V)),
       LocalCover R P D E F a r T B S →
       ExponentialMixing ((∑ i, E i) + ∑ j, F j) (C * Fintype.card V) c :=
  ext a r T B S _ ha har ht hb hs (sub_pos.mpr h) (by linarith only [h])

end
end IsingStability.Stopped
