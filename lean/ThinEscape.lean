import PhaseMean
import PoissonMoment

/-! # Counting a boundary ring as the first of n+1 ordered rings -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {V : Type} [DecidableEq V] [Fintype V] (s : Finset ℝ) (p q : V → Spin V → ℝ)
    (N : V → Finset V) (depth : V → ℕ) (D n : ℕ) (c : V)
    (hD : 0 < D) (hdeg : ∀ i, (N i).card ≤ D)
    (hstep : ∀ i j, j ∈ N i → depth j ≤ depth i + 1)
    (hl : ∀ i, depth i < n → ∀ x y, (∀ j ∈ N i, x j = y j) → p i x = q i y)
    (hc : depth c = 0)

/-- At the outermost sites a discrepancy may start at their own ring.
The extra vertex represents a permanent disagreement outside the box. -/
def thinNbr (i : Option V) : Finset (Option V) :=
  match i with
  | none => ∅
  | some j => if depth j < n then (N j).image some else {none}

def thinDepth (i : Option V) : ℕ := i.elim (n+1) depth

omit [Fintype V] in
theorem thinNbr_card (i : Option V) (hD : 0 < D) (hdeg : ∀ x, (N x).card ≤ D) :
    (thinNbr N depth n i).card ≤ D := by
  cases i with
  | none => simp [thinNbr]
  | some x =>
    simp only [thinNbr]
    split
    · exact Finset.card_image_le.trans (hdeg _)
    rw [Finset.card_singleton]; exact hD

omit [Fintype V] in
theorem thinDepth_step (i j : Option V) (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hj : j ∈ thinNbr N depth n i) :
    thinDepth depth n j ≤ thinDepth depth n i + 1 := by
  cases i with
  | none => simp [thinNbr] at hj
  | some x =>
    simp only [thinNbr] at hj
    split at hj
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
      exact hstep x y hy
    · rw [Finset.mem_singleton.mp hj]
      change n+1 ≤ depth x + 1
      omega

def thinEvent (i : Option V) {k : ℕ} (a : Fin k → Toss V s) : Prop :=
  match i with
  | none => True
  | some x => clockMismatch (Function.Embedding.refl V) (Function.Embedding.refl V) s p q id x a

include hl in
omit [Fintype V] in
theorem thinEvent_step {k : ℕ} (i : Option V) (hi : thinDepth depth n i < n+1)
    (t : Toss V s) (a : Fin k → Toss V s)
    (he : thinEvent s p q i (scanWord true t a)) :
    thinEvent s p q i a ∨ ∃ j ∈ thinNbr N depth n i, t.1 = some (i.getD c) ∧ thinEvent s p q j a := by
  cases i with
  | none => exact Or.inl trivial
  | some x =>
    let e := Function.Embedding.refl V
    change depth x < n+1 at hi
    by_cases hx : depth x < n
    · rcases clockMismatch_step e e s p q id x rfl (N x) (hl x hx) t a he with h|⟨y,hy,ht,ha⟩
      · exact Or.inl h
      exact Or.inr ⟨some y,by simp only [thinNbr,ite_eq_left hx]; exact Finset.mem_image_of_mem _ hy,ht,ha⟩
    by_cases ht : t.1 = some x
    · exact Or.inr ⟨none,by simp [thinNbr,hx],ht,trivial⟩
    left
    obtain ⟨b,hb⟩ := he
    rw [show scanWord true t a = Fin.snoc a t by rfl, clockRun_skip e s p x t a ht,
      id_eq,clockRun_skip e s q x t a ht] at hb
    exact ⟨b,hb⟩

include hD hdeg hstep hl hc in
theorem thin_binomial (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsize : (Fintype.card V:ℝ)*δ ≤ 1) (k : ℕ) :
    wordEvent (tossMass V s δ) k (clockMismatch (Function.Embedding.refl V)
      (Function.Embedding.refl V) s p q id c) ≤ speedBin D true k (n+1) δ := by
  refine local_escape_binomial s (fun i : Option V => i.getD c)
    (fun i {_} => thinEvent s p q i) hs h1 δ hδ hsize (thinNbr N depth n) (thinDepth depth n)
    D (n+1) (fun i => thinNbr_card N depth D n i hD hdeg)
    (fun i j => thinDepth_step N depth n i j hstep) ?_
    (fun {_} => thinEvent_step s p q N depth n c hl) k (n+1) (some c) ?_
  · rintro (_|i) hi a
    · exact (lt_irrefl _ hi).elim
    rintro ⟨b,h⟩
    exact h rfl
  change depth c + (n+1) ≤ _
  rw [hc,zero_add]

end
end IsingStability.Stopped

