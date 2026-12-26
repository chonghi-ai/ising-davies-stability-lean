import SpeedDefs

/-!
# Ordered distance witnesses in a fixed word

Peel the first update in the direction of the scan. By singleton duality,
a fixed endpoint can either be reached without that update, or the update
gives an edge from the current source to a new source. The forward scan
requires the new source to be written. The backward scan requires the old
source to be written, leaving the last vertex free.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V : Type} {D n : ℕ} {g : ShellGraph C S E}
    (G : SpeedGeometry g D) (ψ : C ⊕ S ↪ V) (s : Finset ℝ) (rev : Bool)
    (x : C ⊕ S) (ℓ : ℕ)

/-- The site chosen by this letter is an actual interior site. -/
def scanEdge (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (rev : Bool)
    (x y : C ⊕ S) (v : Option V) : Prop :=
  ∃ i : Inner g, selected g ψ v = some i ∧ i.val = scanSite rev x y ∧
    scanSite rev y x ∈ innerNbr g i

theorem scanEdge_near (y : C ⊕ S) (v : Option V) (h : scanEdge g ψ rev x y v) :
    y ∈ G.near x ∧ v = some (ψ (scanSite rev x y)) := by
  obtain ⟨i,hi,he,hn⟩ := h
  constructor
  · cases rev
    · change i.val = y at he
      rw [← he]
      exact (G.hop i x hn).2
    · change i.val = x at he
      rw [← he]
      exact (G.hop i y hn).1
  · rw [← he]
    exact (selected_eq_some g ψ _ i).mp hi

theorem scanReach_edge (t : Toss V s) (a : Fin n → Toss V s) (z : C ⊕ S)
    (h : z ∈ scanReach g ψ s rev (scanWord rev t a) x) :
    z ∈ scanReach g ψ s rev a x ∨ ∃ y,
      scanEdge g ψ rev x y t.1 ∧ z ∈ scanReach g ψ s rev a y := by
  cases rev with
  | false =>
    change z ∈ infection g ψ s (Fin.cons t a) {x} at h
    rw [infection_backCone_singleton, backCone_tail, Fin.cons_zero, Fin.tail_cons] at h
    cases ht : selected g ψ t.1 with
    | none =>
      rw [ht] at h
      exact Or.inl ((infection_backCone_singleton g ψ s a x z).mpr h)
    | some i =>
      rw [ht] at h
      rcases h with hx | ⟨hi,hn⟩
      · exact Or.inl ((infection_backCone_singleton g ψ s a x z).mpr hx)
      · exact Or.inr ⟨i.val,⟨i,ht,rfl,hn⟩,
          (infection_backCone_singleton g ψ s a i.val z).mpr hi⟩
  | true =>
    change z ∈ backCone g ψ s (Fin.snoc a t) {x} at h
    rw [← infection_backCone_singleton, infection_snoc] at h
    cases ht : selected g ψ t.1 with
    | none =>
      rw [ht] at h
      exact Or.inl ((infection_backCone_singleton g ψ s a z x).mp h)
    | some i =>
      rw [ht] at h
      rcases h with hx | ⟨rfl,y,hn,hy⟩
      · exact Or.inl ((infection_backCone_singleton g ψ s a z x).mp hx)
      · exact Or.inr ⟨y,⟨i,ht,rfl,hn⟩,
          (infection_backCone_singleton g ψ s a z y).mp hy⟩

theorem scanReach_step (t : Toss V s) (a : Fin n → Toss V s) (z : C ⊕ S)
    (h : z ∈ scanReach g ψ s rev (scanWord rev t a) x) :
    z ∈ scanReach g ψ s rev a x ∨ ∃ y ∈ G.near x,
      t.1 = some (ψ (scanSite rev x y)) ∧ z ∈ scanReach g ψ s rev a y := by
  rcases scanReach_edge ψ s rev x t a z h with hx | ⟨y,he,hy⟩
  · exact Or.inl hx
  · obtain ⟨hn,ht⟩ := scanEdge_near G ψ rev x y t.1 he
    exact Or.inr ⟨y,hn,ht,hy⟩

/-- Each used letter lowers the remaining distance requirement by one.
Letters ignored by the witness merely shorten the word. -/
theorem scanFar_step (t : Toss V s) (a : Fin n → Toss V s)
    (h : scanFar G ψ s rev x (ℓ+1) (scanWord rev t a)) :
    scanFar G ψ s rev x (ℓ+1) a ∨ ∃ y ∈ G.near x,
      t.1 = some (ψ (scanSite rev x y)) ∧ scanFar G ψ s rev y ℓ a := by
  obtain ⟨z,hz,hd⟩ := h
  rcases scanReach_step G ψ s rev x t a z hz with hx | ⟨y,hn,ht,hy⟩
  · exact Or.inl ⟨z,hx,hd⟩
  · exact Or.inr ⟨y,hn,ht,z,hy,Nat.le_of_succ_le_succ (hd.trans (G.step x y z hn))⟩

theorem scanFar_empty (a : Fin 0 → Toss V s) :
    ¬ scanFar G ψ s rev x (ℓ+1) a := by
  rintro ⟨z,hz,hd⟩
  have he : z = x := by
    simpa only [scanReach, backCone_zero, infection_zero, ite_self, Set.mem_singleton_iff] using hz
  rw [he,G.zero] at hd
  exact Nat.not_succ_le_zero ℓ hd

theorem scanFar_zero (a : Fin n → Toss V s) :
    scanFar G ψ s rev x 0 a := by
  refine ⟨x,?_,Nat.zero_le _⟩
  cases rev
  · exact infection_includes g ψ s a {x} (Set.mem_singleton x)
  · exact backCone_includes g ψ s a {x} (Set.mem_singleton x)

end
end IsingStability.Stopped
