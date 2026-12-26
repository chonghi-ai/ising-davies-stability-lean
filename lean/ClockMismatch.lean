import ClockProjection
import SpeedBound

/-!
# The mismatch of two extremal pairs is a single event

At a matched clock a new mismatch needs an old mismatch in the
neighbourhood. The sign is existentially quantified before taking
probabilities. No union bound over the two signs is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B V : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ V) (f : B ↪ V) (s : Finset ℝ)
    (p : A → Spin A → ℝ) (q : B → Spin B → ℝ) (φ : A → B) {n : ℕ}

def clockMismatch (x : A) (a : Fin n → Toss V s) : Prop :=
  ∃ b : Bool, clockRun e s p a b x ≠ clockRun f s q a b (φ x)

theorem clockRun_skip (x : A) (t : Toss V s) (a : Fin n → Toss V s)
    (h : t.1 ≠ some (e x)) (b : Bool) :
    clockRun e s p (Fin.snoc a t) b x = clockRun e s p a b x := by
  rw [clockRun_snoc]
  cases hc : clockSite e t.1 with
  | none => rfl
  | some y =>
    have hn : x ≠ y := by
      rintro rfl
      exact h ((clockSite_iff e _ _).mp hc)
    exact Function.update_of_ne hn _ _

theorem clockMismatch_step (x : A) (he : e x = f (φ x)) (N : Finset A)
    (hl : ∀ σ τ, (∀ y ∈ N, σ y = τ (φ y)) → p x σ = q (φ x) τ)
    (t : Toss V s) (a : Fin n → Toss V s)
    (hm : clockMismatch e f s p q φ x (scanWord true t a)) :
    clockMismatch e f s p q φ x a ∨
      ∃ y ∈ N, t.1 = some (e x) ∧ clockMismatch e f s p q φ y a := by
  obtain ⟨b,hb⟩ := hm
  rw [show scanWord true t a = Fin.snoc a t by rfl] at hb
  by_cases ht : t.1 = some (e x)
  · right
    by_contra h
    have ha : ∀ y ∈ N, clockRun e s p a b y = clockRun f s q a b (φ y) := by
      intro y hy
      by_contra hn
      exact h ⟨y,hy,ht,b,hn⟩
    apply hb
    rw [clockRun_snoc, clockRun_snoc, ht, clockSite_hit, he, clockSite_hit]
    simp only [heatRing, Function.update_self, hl _ _ ha]
  · left
    rw [clockRun_skip e s p x t a ht, clockRun_skip f s q (φ x) t a (by rwa [← he])] at hb
    exact ⟨b,hb⟩

omit [DecidableEq A] in
theorem local_escape_binomial [Fintype V] (e : A → V)
    (F : A → {n : ℕ} → (Fin n → Toss V s) → Prop)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsize : (Fintype.card V:ℝ)*δ ≤ 1)
    (N : A → Finset A) (depth : A → ℕ) (D R : ℕ)
    (hdegree : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hz0 : ∀ x, depth x < R → ∀ a : Fin 0 → Toss V s, ¬F x a)
    (hnext : ∀ {m : ℕ} x, depth x < R → ∀ (t : Toss V s) (a : Fin m → Toss V s),
      F x (scanWord true t a) → F x a ∨ ∃ y ∈ N x, t.1 = some (e x) ∧ F y a)
    (n ℓ : ℕ) (x : A) (hx : depth x + ℓ ≤ R) :
    wordEvent (tossMass V s δ) n (F x) ≤ speedBin D true n ℓ δ := by
  have hw := tossMass_nonneg V s hs hδ hsize
  have hu := tossMass_total V s hs h1 δ
  have hz (m : ℕ) (z : A) :
      wordEvent (tossMass V s δ) m (F z) ≤ speedBin D true m 0 δ := by
    rw [speedBin_zero, ← wordEvent_all _ hu m]
    exact wordEvent_mono _ hw fun _ _ => trivial
  induction n generalizing x ℓ with
  | zero =>
    cases ℓ with
    | zero => exact hz _ _
    | succ ℓ =>
      rw [speedBin_eq_zero_of_lt _ _ _ _ _ (Nat.succ_pos _)]
      have h : ∀ a : Fin 0 → Toss V s, ¬F x a :=
        hz0 x (by omega)
      simp [wordEvent, eventFlag, h]
  | succ n ih =>
    cases ℓ with
    | zero => exact hz _ _
    | succ ℓ =>
      have hi : depth x < R := by omega
      have h := hnext (m := n) x hi
      by_cases hℓ : ℓ = 0
      · subst ℓ
        rw [speedBin_one_back]
        refine (wordEvent_peel s hs h1 δ hδ hsize true ({x} : Finset A) (fun _ => e x)
          _ (F x) (fun _ _ => True) ?_).trans ?_
        · intro t a hm
          rcases h t a hm with h' | ⟨_,_,ht,_⟩
          · exact .inl h'
          · exact .inr ⟨x,Finset.mem_singleton_self _,ht,trivial⟩
        · simpa only [Finset.sum_singleton, wordEvent_all _ hu, mul_one] using
            add_le_add (ih 1 x hx) (le_refl δ)
      rw [speedBin_step D true n ℓ δ (fun _ => hℓ)]
      refine (wordEvent_peel s hs h1 δ hδ hsize true (N x) (fun _ => e x)
        _ (F x) (fun y => F y) h).trans
          (add_le_add (ih _ x hx) ?_)
      calc
        _ ≤ ∑ _y ∈ N x, δ * speedBin D true n ℓ δ :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
            (ih ℓ y (by have := hstep x y hy; omega)) hδ
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdegree x))
            (mul_nonneg hδ (speedBin_nonneg _ _ _ _ _ hδ))

theorem mismatch_binomial [Fintype V]
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsize : (Fintype.card V:ℝ)*δ ≤ 1)
    (N : A → Finset A) (depth : A → ℕ) (D R : ℕ)
    (hdegree : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (he : ∀ x, depth x < R → e x = f (φ x))
    (hl : ∀ x, depth x < R → ∀ σ τ, (∀ y ∈ N x, σ y = τ (φ y)) → p x σ = q (φ x) τ)
    (n ℓ : ℕ) (x : A) (hx : depth x + ℓ ≤ R) :
    wordEvent (tossMass V s δ) n (clockMismatch e f s p q φ x) ≤ speedBin D true n ℓ δ := by
  refine local_escape_binomial s e (fun x {_} => clockMismatch e f s p q φ x)
    hs h1 δ hδ hsize N depth D R hdegree hstep ?_ ?_ n ℓ x hx
  · exact fun _ _ _ ⟨_,hb⟩ => hb rfl
  · intro m z hz
    exact clockMismatch_step e f s p q φ z (he z hz) (N z) (hl z hz)

end
end IsingStability.Stopped
