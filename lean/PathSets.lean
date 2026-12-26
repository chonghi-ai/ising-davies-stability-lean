import PathDefs

/-!
# The two directions of pathwise dependence

The same finite word acts forwards on an initial infection set and backwards
on a terminal test set. The suffix after any split determines the cone at the
split. The prefix determines the infection set at the same time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V : Type} (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)

theorem coreOnly_subset {U K : Set (C ⊕ S)} (h : U ⊆ K) (hk : coreOnly K) :
    coreOnly U := fun x hx => hk x (h hx)

theorem infect_includes (i : Option (Inner g)) (U : Set (C ⊕ S)) :
    U ⊆ infect g i U := by
  cases i
  · exact Set.Subset.rfl
  · exact fun _ hx => Or.inl hx

theorem depend_includes (i : Option (Inner g)) (K : Set (C ⊕ S)) :
    K ⊆ depend g i K := by
  cases i
  · exact Set.Subset.rfl
  · exact fun _ hx => Or.inl hx

def infection : {n : ℕ} → (Fin n → Toss V s) → Set (C ⊕ S) → Set (C ⊕ S)
  | 0, _, U => U
  | n+1, a, U => infection (n := n) (Fin.tail a) (infect g (selected g ψ (a 0).1) U)

def backCone : {n : ℕ} → (Fin n → Toss V s) → Set (C ⊕ S) → Set (C ⊕ S)
  | 0, _, K => K
  | n+1, a, K => depend g (selected g ψ (a 0).1) (backCone (n := n) (Fin.tail a) K)

theorem infection_zero (a : Fin 0 → Toss V s) (U : Set (C ⊕ S)) :
    infection g ψ s a U = U := by rw [infection]

theorem backCone_zero (a : Fin 0 → Toss V s) (K : Set (C ⊕ S)) :
    backCone g ψ s a K = K := by rw [backCone]

variable {n m : ℕ}

theorem infection_tail (a : Fin (n+1) → Toss V s) (U : Set (C ⊕ S)) :
    infection g ψ s a U = infection g ψ s (Fin.tail a) (infect g (selected g ψ (a 0).1) U) := by
  rw [infection]

theorem backCone_tail (a : Fin (n+1) → Toss V s) (K : Set (C ⊕ S)) :
    backCone g ψ s a K = depend g (selected g ψ (a 0).1) (backCone g ψ s (Fin.tail a) K) := by
  rw [backCone]

theorem infection_includes (a : Fin n → Toss V s) (U : Set (C ⊕ S)) :
    U ⊆ infection g ψ s a U := by
  induction n generalizing U with
  | zero => rw [infection_zero]
  | succ n ih =>
    rw [infection_tail]
    exact Set.Subset.trans (infect_includes _ _ _) (ih _ _)

theorem backCone_includes (a : Fin n → Toss V s) (K : Set (C ⊕ S)) :
    K ⊆ backCone g ψ s a K := by
  induction n with
  | zero => rw [backCone_zero]
  | succ n ih =>
    rw [backCone_tail]
    exact Set.Subset.trans (ih _) (depend_includes _ _ _)

theorem infection_last (a : Fin (n+1) → Toss V s) (U : Set (C ⊕ S)) :
    infection g ψ s a U =
      infect g (selected g ψ (a (Fin.last n)).1) (infection g ψ s (Fin.init a) U) := by
  induction n generalizing U with
  | zero => rw [infection_tail, infection_zero, infection_zero]; rfl
  | succ n ih =>
    rw [infection_tail, ih, infection_tail g ψ s (Fin.init a)]
    rfl

theorem backCone_last (a : Fin (n+1) → Toss V s) (K : Set (C ⊕ S)) :
    backCone g ψ s a K =
      backCone g ψ s (Fin.init a) (depend g (selected g ψ (a (Fin.last n)).1) K) := by
  induction n with
  | zero => rw [backCone_tail, backCone_zero, backCone_zero]; rfl
  | succ n ih =>
    rw [backCone_tail, ih, backCone_tail g ψ s (Fin.init a)]
    rfl

theorem infection_snoc (a : Fin n → Toss V s) (t : Toss V s) (U : Set (C ⊕ S)) :
    infection g ψ s (Fin.snoc a t) U =
      infect g (selected g ψ t.1) (infection g ψ s a U) := by
  rw [infection_last, Fin.snoc_last, Fin.init_snoc]

theorem backCone_snoc (a : Fin n → Toss V s) (t : Toss V s) (K : Set (C ⊕ S)) :
    backCone g ψ s (Fin.snoc a t) K =
      backCone g ψ s a (depend g (selected g ψ t.1) K) := by
  rw [backCone_last, Fin.snoc_last, Fin.init_snoc]

theorem infection_append (a : Fin n → Toss V s) (b : Fin m → Toss V s)
    (U : Set (C ⊕ S)) :
    infection g ψ s (Fin.append a b) U = infection g ψ s b (infection g ψ s a U) := by
  induction m with
  | zero =>
    have he : Fin.append a b = a := funext (fun i => Fin.append_left a b i)
    rw [infection_zero, he]
  | succ m ih =>
    rw [← Fin.snoc_init_self b, Fin.append_snoc, infection_snoc, infection_snoc, ih]

theorem backCone_append (a : Fin n → Toss V s) (b : Fin m → Toss V s)
    (K : Set (C ⊕ S)) :
    backCone g ψ s (Fin.append a b) K = backCone g ψ s a (backCone g ψ s b K) := by
  induction m generalizing K with
  | zero =>
    have he : Fin.append a b = a := funext (fun i => Fin.append_left a b i)
    rw [backCone_zero, he]
  | succ m ih =>
    rw [← Fin.snoc_init_self b, Fin.append_snoc, backCone_snoc, backCone_snoc, ih]

theorem infect_depend_disjoint (i : Option (Inner g)) (U K : Set (C ⊕ S)) :
    Disjoint (infect g i U) K ↔ Disjoint U (depend g i K) := by
  cases i with
  | none => rfl
  | some j =>
    rw [Set.disjoint_left, Set.disjoint_left]
    constructor
    · intro h x hx he
      rcases he with he | ⟨hj,hn⟩
      · exact h (Or.inl hx) he
      · exact h (Or.inr ⟨rfl,x,hn,hx⟩) hj
    · intro h x hx he
      rcases hx with hx | ⟨rfl,y,hn,hy⟩
      · exact h hx (Or.inl he)
      · exact h hy (Or.inr ⟨he,hn⟩)

/-- The two set recursions are dual on each individual word. -/
theorem infection_backCone_disjoint (a : Fin n → Toss V s) (U K : Set (C ⊕ S)) :
    Disjoint (infection g ψ s a U) K ↔ Disjoint U (backCone g ψ s a K) := by
  induction n generalizing U with
  | zero => rw [infection_zero, backCone_zero]
  | succ n ih => rw [infection_tail, backCone_tail, ih, infect_depend_disjoint]

theorem infection_backCone_singleton (a : Fin n → Toss V s) (j k : C ⊕ S) :
    k ∈ infection g ψ s a {j} ↔ j ∈ backCone g ψ s a {k} := by
  have h := infection_backCone_disjoint g ψ s a {j} {k}
  rw [Set.disjoint_singleton_right, Set.disjoint_singleton_left] at h
  exact not_iff_not.mp h

end
end IsingStability.Stopped
