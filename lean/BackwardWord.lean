import PathRun
import PathSets
import SandwichStep

/-!
# Following a backward cone through a chronological word

For a terminal set K the first step needs the cone of the remaining word
expanded by the first selected neighbourhood. Bounds on that expanded set
propagate to the cone of the remainder. The input blocks may have arbitrary
support and the two bounding configurations need not be constant.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V W : Type} [Fintype C] [Fintype S] [Fintype W]
    [DecidableEq C] [DecidableEq S] [DecidableEq V]
    (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)

include hδ hJ hβ hq

/-- The common evolution may split a column. Only one contributing label
with the same two cores is required for the bounds. -/
theorem pathStep_sandwich (t : Toss V s) (K : Set (C ⊕ S))
    (hK : coreOnly (depend g (selected g ψ t.1) K)) (lo hi : Spin V)
    (y : LiveBlocks C S W)
    (hy : ∀ x, y x ≠ 0 → pairBetween ψ (depend g (selected g ψ t.1) K) lo hi x)
    (z : Live C S) (hz : pathStep g ψ s J h β H δ t y z ≠ 0) :
    pairBetween ψ K (heatRing q t.1 (Midpoint.mark s t.2.val) lo)
      (heatRing q t.1 (Midpoint.mark s t.2.val) hi) z := by
  have hc (x : Live C S) (hx : commonRun H δ y x ≠ 0) :
      pairBetween ψ (depend g (selected g ψ t.1) K) lo hi x := by
    obtain ⟨w,hw,hwx⟩ := commonBlock_witness (restrictedGen H) δ hδ y x hx
    exact pairBetween_same_core ψ _ hK lo hi w x hwx (hy w hw)
  cases ht : selected g ψ t.1 with
  | none =>
    rw [pathStep_none g ψ s J h β H δ t ht] at hz
    rw [ht] at hK hc
    exact pair_sandwich_miss g ψ q t.1 ((selected_eq_none g ψ t.1).mp ht)
      _ K hK lo hi z (hc z hz)
  | some i =>
    rw [pathStep_some g ψ s J h β H δ t i ht] at hz
    obtain ⟨x,hx,hxz⟩ := markedGain_witness _ _ _ _ _ hz
    rw [ht] at hc
    rw [(selected_eq_some g ψ t.1 i).mp ht]
    exact pair_sandwich_step g ψ J h β hJ hβ q hq i _ K lo hi x z (hc x hx) hxz

/-- General form of (4.8) with arbitrary initial bounds on the initial cone. -/
theorem pathRun_sandwich_of_bounds {n : ℕ} (a : Fin n → Toss V s)
    (K : Set (C ⊕ S)) (hK : coreOnly (backCone g ψ s a K)) (lo hi : Spin V)
    (y : LiveBlocks C S W)
    (hy : ∀ x, y x ≠ 0 → pairBetween ψ (backCone g ψ s a K) lo hi x)
    (z : Live C S) (hz : pathRun g ψ s J h β H δ a y z ≠ 0) :
    pairBetween ψ K (heatRun q s a lo) (heatRun q s a hi) z := by
  induction n generalizing lo hi y with
  | zero =>
    rw [pathRun_zero] at hz
    rw [backCone_zero] at hy
    rw [heatRun, heatRun]
    exact hy z hz
  | succ n ih =>
    rw [backCone_tail] at hK hy
    rw [pathRun_tail] at hz
    rw [heatRun, heatRun]
    exact ih (Fin.tail a) (coreOnly_subset (depend_includes _ _ _) hK) _ _ _
      (pathStep_sandwich g ψ s J h β H δ hδ hJ hβ q hq (a 0) _ hK lo hi y hy) hz

/-- Extremal initial configurations bound every surviving pair on K,
provided its full backward cone avoids both shared layers. -/
theorem pathRun_sandwich {n : ℕ} (a : Fin n → Toss V s)
    (K : Set (C ⊕ S)) (hK : coreOnly (backCone g ψ s a K))
    (y : LiveBlocks C S W) (z : Live C S) (hz : pathRun g ψ s J h β H δ a y z ≠ 0) :
    pairBetween ψ K (heatRun q s a (fun _ => false)) (heatRun q s a (fun _ => true)) z := by
  refine pathRun_sandwich_of_bounds g ψ s J h β H δ hδ hJ hβ q hq a K hK
    (fun _ => false) (fun _ => true) y ?_ z hz
  intro x _
  constructor <;> intro k _ <;> exact ⟨Bool.false_le _, Bool.le_true _⟩

end
end IsingStability.Stopped
