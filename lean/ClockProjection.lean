import ComparisonLaw
import TossOperators
import SpeedEvents

/-!
# A common finite clock for systems of different sizes

Each site has one clock label. Unused labels act as null updates.
Projection preserves the law, including the null probability.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

variable {A V : Type} (e : A ↪ V) (s : Finset ℝ)

def clockSite : Option V → Option A
  | none => none
  | some v => Function.extend e some (fun _ => none) v

theorem clockSite_hit (x : A) : clockSite e (some (e x)) = some x :=
  e.injective.extend_apply some (fun _ => none) x

theorem clockSite_iff (v : Option V) (x : A) : clockSite e v = some x ↔ v = some (e x) := by
  refine ⟨?_, fun h => h.symm ▸ clockSite_hit e x⟩
  cases v with
  | none => simp [clockSite]
  | some v =>
    by_cases hv : v ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hv
      rw [clockSite_hit]
      intro h
      rw [Option.some.inj h]
    · simp only [clockSite, Function.extend_apply' _ _ v hv, reduceCtorEq, false_implies]

def readClock (t : Toss V s) : Toss A s := (clockSite e t.1, t.2)

theorem clock_mean [Fintype A] [Fintype V]
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (f : Option A → ℝ → ℝ) (hf : ∀ u, f none u = f none 0) :
    (∑ t : Toss V s, tossMass V s δ t • f (clockSite e t.1) (Midpoint.mark s t.2.val)) =
    (∑ t : Toss A s, tossMass A s δ t • f t.1 (Midpoint.mark s t.2.val)) := by
  let g := fun i => f (some i)
  refine Eq.trans ?_ ((route_average e s (f none 0) g hs h1 δ).trans
    ((toss_average A s hs h1 δ (f none 0) g).symm.trans ?_))
  · apply Fintype.sum_congr
    rintro ⟨_|v,x⟩
    · exact congrArg (fun r => _ • r) (hf _)
    by_cases hv : v ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hv
      rw [route_hit]
      simp only [clockSite_hit, g]
    · rw [route_miss _ _ _ _ v hv]
      simp only [clockSite, Function.extend_apply' _ _ v hv, hf]
  · apply Fintype.sum_congr
    rintro ⟨_|i,x⟩
    · simp only [hf]
    · rfl

variable [DecidableEq A] (p : A → Spin A → ℝ)
def clockRun {n : ℕ} (a : Fin n → Toss V s) (b : Bool) : Spin A :=
  heatRun p s (readClock e s ∘ a) (fun _ => b)

theorem heatRun_snoc {n : ℕ} (a : Fin n → Toss A s) (t : Toss A s) (x : Spin A) :
    heatRun p s (Fin.snoc a t) x =
    heatRing p t.1 (Midpoint.mark s t.2.val) (heatRun p s a x) := by
  induction n generalizing x with
  | zero =>
    rw [heatRun]
    simp only [heatRun, Fin.snoc_zero]
  | succ n ih =>
    obtain ⟨⟨u,b⟩,rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Toss A s)).surjective a
    change heatRun p s (Fin.snoc (Fin.cons u b) t) x =
      heatRing p t.1 _ (heatRun p s (Fin.cons u b) x)
    rw [← Fin.cons_snoc_eq_snoc_cons, heatRun_cons, heatRun_cons, ih]

theorem clockRun_snoc {n : ℕ} (a : Fin n → Toss V s) (t : Toss V s) (b : Bool) :
    clockRun e s p (Fin.snoc a t) b =
      heatRing p (clockSite e t.1) (Midpoint.mark s t.2.val) (clockRun e s p a b) := by
  have h : readClock e s ∘ Fin.snoc a t = Fin.snoc (readClock e s ∘ a) (readClock e s t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  unfold clockRun
  rw [h, heatRun_snoc]
  rfl

end
end IsingStability.Stopped

