import SpeedEvents
import SpeedScan

/-!
# Pascal recursion for the probability of an ordered transmission

Each edge uses one site choice and leaves an independent shorter word.
At backward distance one, the sole required choice is the starting site.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

variable {C S E V X : Type} [Fintype V] {n D : ℕ}
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsize : (Fintype.card V:ℝ)*δ ≤ 1)

include hs h1 hδ hsize

theorem wordEvent_peel (rev : Bool) (N : Finset X) (v : X → V)
    (P : (Fin (n+1) → Toss V s) → Prop)
    (Q : (Fin n → Toss V s) → Prop) (R : X → (Fin n → Toss V s) → Prop)
    (h : ∀ t a, P (scanWord rev t a) → Q a ∨ ∃ x ∈ N, t.1 = some (v x) ∧ R x a) :
    wordEvent (tossMass V s δ) (n+1) P ≤
      wordEvent (tossMass V s δ) n Q + ∑ x ∈ N, δ * wordEvent (tossMass V s δ) n (R x) := by
  let w := tossMass V s δ
  have hw := tossMass_nonneg V s hs hδ hsize
  have hu : ∑ t, w t = 1 := tossMass_total V s hs h1 δ
  rw [wordEvent_scan _ rev]
  calc
    _ ≤ ∑ t, w t * (wordEvent w n Q +
        ∑ x ∈ N, eventFlag (t.1 = some (v x)) * wordEvent w n (R x)) := by
      refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw t)
      refine (wordEvent_mono w hw (Q := fun a =>
        Q a ∨ ∃ x ∈ N, t.1 = some (v x) ∧ R x a) (h t)).trans ?_
      refine (wordEvent_union w hw Q _).trans (add_le_add le_rfl ?_)
      refine (wordEvent_exists w hw N (fun x a => t.1 = some (v x) ∧ R x a)).trans ?_
      exact Finset.sum_le_sum fun x _ => (wordEvent_letter s δ t (v x) (R x)).le
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu, one_mul]
      congr 1
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, tossMass_flag s δ hs h1 (v x)]

variable {g : ShellGraph C S E} (G : SpeedGeometry g D)
    (ψ : C ⊕ S ↪ V)

theorem scanFar_recurrence (rev : Bool) (x : C ⊕ S) (n ℓ : ℕ) :
    wordEvent (tossMass V s δ) (n+1) (scanFar G ψ s rev x (ℓ+1)) ≤
      wordEvent (tossMass V s δ) n (scanFar G ψ s rev x (ℓ+1)) +
      ∑ y ∈ G.near x, δ * wordEvent (tossMass V s δ) n (scanFar G ψ s rev y ℓ) :=
  wordEvent_peel s hs h1 δ hδ hsize rev (G.near x) (fun y => ψ (scanSite rev x y))
    _ _ (fun y => scanFar G ψ s rev y ℓ) (scanFar_step G ψ s rev x ℓ)

/-- All terminal neighbours require precisely the same last site test.
There is only one term even when the degree is large. -/
theorem scanFar_backward_one (x : C ⊕ S) (n : ℕ) :
    wordEvent (tossMass V s δ) (n+1) (scanFar G ψ s true x 1) ≤
      wordEvent (tossMass V s δ) n (scanFar G ψ s true x 1) + δ := by
  have h := wordEvent_peel (n := n) s hs h1 δ hδ hsize true ({()} : Finset Unit)
    (fun _ => ψ x) (scanFar G ψ s true x 1) (scanFar G ψ s true x 1)
    (fun _ _ => True) (by
      intro t a ha
      rcases scanFar_step G ψ s true x 0 t a ha with h | ⟨y,_,hy,_⟩
      · exact Or.inl h
      · exact Or.inr ⟨(), Finset.mem_singleton_self _,hy,trivial⟩)
  simpa only [Finset.sum_singleton, wordEvent_all _ (tossMass_total V s hs h1 δ),
    mul_one] using h

end
end IsingStability.Stopped
