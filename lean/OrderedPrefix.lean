import SpeedScan

/-!
# A witness with exactly the required number of ordered updates

The vertices and times are indexed by Fin (ℓ+1) and Fin ℓ respectively.
A prefix ends as soon as ℓ edges have been used. Its last vertex need not
have distance ℓ from the source. Only the full trajectory is known to
reach that distance. In the backward scan the last vertex needs no write.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V : Type} {D n ℓ : ℕ} {g : ShellGraph C S E}
    (G : SpeedGeometry g D) (ψ : C ⊕ S ↪ V) (s : Finset ℝ) (rev : Bool)

def scanIndex (rev : Bool) (i : Fin n) : Fin (n+1) :=
  if rev then i.castSucc else i.succ

def scanFront (rev : Bool) (n : ℕ) : Fin (n+1) :=
  if rev then Fin.last n else 0

def scanOrder (rev : Bool) (τ : Fin ℓ → Fin n) : Prop :=
  if rev then StrictAnti τ else StrictMono τ

theorem scanWord_index {Ω : Type} (t : Ω) (a : Fin n → Ω) (i : Fin n) :
    scanWord rev t a (scanIndex rev i) = a i := by
  cases rev
  · exact Fin.cons_succ (α := fun _ => Ω) t a i
  · exact Fin.snoc_castSucc (α := fun _ => Ω) t a i

theorem scanWord_front {Ω : Type} (t : Ω) (a : Fin n → Ω) :
    scanWord rev t a (scanFront rev n) = t := by
  cases rev
  · exact Fin.cons_zero (α := fun _ => Ω) t a
  · exact Fin.snoc_last (α := fun _ => Ω) t a

theorem scanWord_split {Ω : Type} (a : Fin (n+1) → Ω) :
    ∃ (t : Ω) (b : Fin n → Ω), a = scanWord rev t b := by
  cases rev
  · exact ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
  · exact ⟨a (Fin.last n), Fin.init a, (Fin.snoc_init_self a).symm⟩

theorem scanOrder_skip (τ : Fin ℓ → Fin n) (hτ : scanOrder rev τ) :
    scanOrder rev (fun i => scanIndex rev (τ i)) := by
  cases rev
  · exact fun _ _ h => Fin.succ_lt_succ_iff.mpr ((show StrictMono τ from hτ) h)
  · exact fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr ((show StrictAnti τ from hτ) h)

theorem scanOrder_take (τ : Fin ℓ → Fin n) (hτ : scanOrder rev τ) :
    scanOrder rev (Fin.cons (α := fun _ => Fin (n+1)) (scanFront rev n)
      (fun i => scanIndex rev (τ i))) := by
  cases rev
  · change StrictMono _
    intro i j h
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero i) h)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact Fin.succ_pos (τ j)
      | succ i =>
        simp only [Fin.cons_succ]
        exact (scanOrder_skip false τ hτ : StrictMono _) (Fin.succ_lt_succ_iff.mp h)
  · change StrictAnti _
    intro i j h
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero i) h)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact Fin.castSucc_lt_last (τ j)
      | succ i =>
        simp only [Fin.cons_succ]
        exact (scanOrder_skip true τ hτ : StrictAnti _) (Fin.succ_lt_succ_iff.mp h)

def OrderedPrefix (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
    (rev : Bool) (x : C ⊕ S) (ℓ : ℕ) (a : Fin n → Toss V s) : Prop :=
  ∃ (v : Fin (ℓ+1) → C ⊕ S) (τ : Fin ℓ → Fin n),
    v 0 = x ∧ scanOrder rev τ ∧
      ∀ i : Fin ℓ, scanEdge g ψ rev (v i.castSucc) (v i.succ) (a (τ i)).1

variable (x : C ⊕ S) (ℓ : ℕ)

theorem orderedPrefix_zero (a : Fin n → Toss V s) :
    OrderedPrefix g ψ s rev x 0 a := by
  refine ⟨fun _ => x, Fin.elim0, rfl, ?_, fun i => i.elim0⟩
  cases rev
  · exact fun i => i.elim0
  · exact fun i => i.elim0

theorem orderedPrefix_skip (t : Toss V s) (a : Fin n → Toss V s)
    (h : OrderedPrefix g ψ s rev x ℓ a) : OrderedPrefix g ψ s rev x ℓ (scanWord rev t a) := by
  obtain ⟨v,τ,hx,ht,he⟩ := h
  refine ⟨v,fun i => scanIndex rev (τ i),hx,scanOrder_skip rev τ ht,?_⟩
  intro i
  rw [scanWord_index]
  exact he i

theorem orderedPrefix_take (y : C ⊕ S) (t : Toss V s) (a : Fin n → Toss V s)
    (h : scanEdge g ψ rev x y t.1) (h' : OrderedPrefix g ψ s rev y ℓ a) :
    OrderedPrefix g ψ s rev x (ℓ+1) (scanWord rev t a) := by
  obtain ⟨v,τ,hx,ht,he⟩ := h'
  refine ⟨Fin.cons x v, Fin.cons (scanFront rev n) (fun i => scanIndex rev (τ i)),
    Fin.cons_zero _ _,scanOrder_take rev τ ht,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hx, scanWord_front]
    exact h
  | succ i =>
    simp only [Fin.castSucc_succ, Fin.cons_succ, scanWord_index]
    exact he i

/-- Extract exactly ℓ legal edges with strictly ordered times in the original word. -/
theorem scanFar_orderedPrefix (a : Fin n → Toss V s)
    (h : scanFar G ψ s rev x ℓ a) : OrderedPrefix g ψ s rev x ℓ a := by
  induction n generalizing x ℓ with
  | zero =>
    cases ℓ with
    | zero => exact orderedPrefix_zero ψ s rev x a
    | succ ℓ => exact False.elim (scanFar_empty G ψ s rev x ℓ a h)
  | succ n ih =>
    cases ℓ with
    | zero => exact orderedPrefix_zero ψ s rev x a
    | succ ℓ =>
      obtain ⟨t,b,rfl⟩ := scanWord_split rev a
      obtain ⟨z,hz,hd⟩ := h
      rcases scanReach_edge ψ s rev x t b z hz with hx | ⟨y,he,hy⟩
      · exact orderedPrefix_skip ψ s rev x (ℓ+1) t b (ih x _ b ⟨z,hx,hd⟩)
      · have hn := (scanEdge_near G ψ rev x y t.1 he).1
        have hl := Nat.le_of_succ_le_succ (hd.trans (G.step x y z hn))
        exact orderedPrefix_take ψ s rev x ℓ y t b he (ih y ℓ b ⟨z,hy,hl⟩)

theorem orderedPrefix_le_length (a : Fin n → Toss V s)
    (h : OrderedPrefix g ψ s rev x ℓ a) : ℓ ≤ n := by
  obtain ⟨_,τ,_,ht,_⟩ := h
  have hi : Function.Injective τ := by
    cases rev
    · exact (show StrictMono τ from ht).injective
    · exact (show StrictAnti τ from ht).injective
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective τ hi

theorem scanFar_le_length (a : Fin n → Toss V s)
    (h : scanFar G ψ s rev x ℓ a) : ℓ ≤ n :=
  orderedPrefix_le_length ψ s rev x ℓ a (scanFar_orderedPrefix G ψ s rev x ℓ a h)

end
end IsingStability.Stopped
