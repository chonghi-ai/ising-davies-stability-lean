import PathDefs
import BlockWitness

/-!
# One deterministic word in the actual stopped dynamics

The state is the Batch 05 product Γ, evaluated on an arbitrary initial
array. The first letter always applies the common flow, even when the
selected comparison site lies outside the mapped interior.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V W : Type} (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V)

theorem selected_hit (i : Inner g) :
    selected g ψ (some (ψ i.val)) = some i :=
  (innerMap g ψ).injective.extend_apply some (fun _ => none) i

theorem selected_eq_some (v : Option V) (i : Inner g) :
    selected g ψ v = some i ↔ v = some (ψ i.val) := by
  refine ⟨?_, fun h => h.symm ▸ selected_hit g ψ i⟩
  cases v with
  | none => simp [selected]
  | some v =>
    by_cases hv : v ∈ Set.range (innerMap g ψ)
    · obtain ⟨j,rfl⟩ := hv
      change selected g ψ (some (ψ j.val)) = some i → _
      rw [selected_hit]
      intro he
      rw [Option.some.inj he]
      rfl
    · simp only [selected, Function.extend_apply' _ _ v hv, reduceCtorEq, false_implies]

theorem selected_eq_none (v : Option V) :
    selected g ψ v = none ↔ ∀ i : Inner g, v ≠ some (ψ i.val) := by
  constructor
  · intro he i hi
    rw [hi, selected_hit] at he
    contradiction
  · intro hn
    cases he : selected g ψ v with
    | none => rfl
    | some i => exact (hn i ((selected_eq_some g ψ v i).mp he)).elim

variable (s : Finset ℝ)

theorem route_selected {Y : Type} (z : Y) (f : Inner g → ℝ → Y) (a : Toss V s) :
    route (innerMap g ψ) s z f a =
      match selected g ψ a.1 with
      | none => z
      | some i => f i (Midpoint.mark s a.2.val) := by
  rcases a with ⟨_|v,x⟩
  · rfl
  by_cases hv : v ∈ Set.range (innerMap g ψ)
  · obtain ⟨i,rfl⟩ := hv
    rw [route_hit]
    have ht : selected g ψ (some (innerMap g ψ i)) = some i := selected_hit g ψ i
    simp only [ht]
  · rw [route_miss _ _ _ _ v hv]
    simp only [selected, Function.extend_apply' _ _ v hv]

abbrev LiveBlocks (C S W : Type) := Live C S → Block W

variable [Fintype C] [Fintype S] [DecidableEq C] [DecidableEq S] [Fintype W]
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ)

def commonRun (y : LiveBlocks C S W) : LiveBlocks C S W :=
  blockFlow (liftCore (Spin C × Spin C) (restrictedGen H)) δ y

def pathStep (a : Toss V s) (y : LiveBlocks C S W) : LiveBlocks C S W :=
  routedGain (pBall g J h β) (fun i => writeSpin i.val) (innerMap g ψ) s a (commonRun H δ y)

def pathRun {n : ℕ} (a : Fin n → Toss V s) (y : LiveBlocks C S W) : LiveBlocks C S W :=
  decodeB (gammaWord (pBall g J h β) (fun i => writeSpin i.val) (innerMap g ψ) s
    (restrictedGen H) δ a (encodeB y))

theorem pathStep_none (a : Toss V s) (ha : selected g ψ a.1 = none) (y : LiveBlocks C S W) :
    pathStep g ψ s J h β H δ a y = commonRun H δ y := by
  unfold pathStep routedGain
  rw [route_selected, ha]
  rfl

theorem pathStep_some (a : Toss V s) (i : Inner g) (ha : selected g ψ a.1 = some i)
    (y : LiveBlocks C S W) :
    pathStep g ψ s J h β H δ a y =
      markedGain (pBall g J h β i) (writeSpin i.val) (Midpoint.mark s a.2.val)
        (commonRun H δ y) := by
  unfold pathStep routedGain
  rw [route_selected, ha]

theorem pathRun_zero (a : Fin 0 → Toss V s) (y : LiveBlocks C S W) :
    pathRun g ψ s J h β H δ a y = y := by
  rw [pathRun, gammaWord_zero]
  rfl

theorem pathRun_tail {n : ℕ} (a : Fin (n+1) → Toss V s) (y : LiveBlocks C S W) :
    pathRun g ψ s J h β H δ a y =
      pathRun g ψ s J h β H δ (Fin.tail a) (pathStep g ψ s J h β H δ (a 0) y) := by
  unfold pathRun gammaWord
  rw [branchProduct_tail]
  rfl

theorem pathRun_snoc {n : ℕ} (a : Fin n → Toss V s) (t : Toss V s) (y : LiveBlocks C S W) :
    pathRun g ψ s J h β H δ (Fin.snoc a t) y =
      pathStep g ψ s J h β H δ t (pathRun g ψ s J h β H δ a y) :=
  gammaWord_snoc _ _ _ _ _ _ a t y

theorem pathRun_pos (hH : IsGKLS H) (hδ : 0 ≤ δ) {n : ℕ}
    (a : Fin n → Toss V s) (y : LiveBlocks C S W) (hy : ∀ i, psd (y i)) :
    ∀ z, psd (pathRun g ψ s J h β H δ a y z) :=
  (gammaWord_valid (pBall g J h β) (fun i => writeSpin i.val) (innerMap g ψ)
    s H hH δ hδ a y hy).1

end
end IsingStability.Stopped
