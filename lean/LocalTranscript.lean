import ClockMismatch

/-!
# Local histories with arbitrary exterior

Keep the clock labels at a finite set of sites. A history records
only the spins after each successive ring. On sites at depth < k,
the update rule is imposed. The other sites may be chosen afresh
at every step, even as a function of the future. The same transcript
uses one clock word for the two extreme initial configurations.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [DecidableEq A] (s : Finset ℝ) (p : A → Spin A → ℝ)
    (depth : A → ℕ) (k : ℕ)

def localHistory : {n : ℕ} → (Fin n → Toss A s) → (Bool → Spin A) → Prop
  | 0, _, U => ∀ x, depth x < k → ∀ b, U b x = b
  | n+1, a, U => ∃ W, localHistory (n := n) (Fin.init a) W ∧
      ∀ x, depth x < k → ∀ b, U b x =
        heatRing p (a (Fin.last n)).1 (Midpoint.mark s (a (Fin.last n)).2.val) (W b) x

variable {n : ℕ}

theorem localHistory_snoc (a : Fin n → Toss A s) (t : Toss A s) (U : Bool → Spin A) :
    localHistory s p depth k (Fin.snoc a t) U ↔ ∃ W, localHistory s p depth k a W ∧
      ∀ x, depth x < k → ∀ b, U b x =
        heatRing p t.1 (Midpoint.mark s t.2.val) (W b) x := by
  rw [localHistory, Fin.init_snoc, Fin.snoc_last]

def periodicEnds (a : Fin n → Toss A s) (b : Bool) : Spin A :=
  heatRun p s a (fun _ => b)

theorem periodic_history (a : Fin n → Toss A s) :
    localHistory s p depth k a (periodicEnds s p a) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    rw [← Fin.snoc_init_self a, localHistory_snoc]
    refine ⟨_,ih (Fin.init a),fun x _ b => ?_⟩
    unfold periodicEnds
    rw [heatRun_snoc]

def exteriorInfluence (x : A) (a : Fin n → Toss A s) : Prop :=
  ∃ U, localHistory s p depth k a U ∧ ∃ b, U b x ≠ periodicEnds s p a b x

theorem exterior_step (N : A → Finset A)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (x : A) (hx : depth x < k) (t : Toss A s) (a : Fin n → Toss A s)
    (he : exteriorInfluence s p depth k x (scanWord true t a)) :
    exteriorInfluence s p depth k x a ∨
      ∃ y ∈ N x, t.1 = some x ∧ exteriorInfluence s p depth k y a := by
  obtain ⟨U,hU,b,hb⟩ := he
  rw [show scanWord true t a = Fin.snoc a t by rfl] at hU hb
  obtain ⟨W,hW,hw⟩ := (localHistory_snoc s p depth k a t U).mp hU
  rw [hw x hx b, periodicEnds, heatRun_snoc] at hb
  by_cases ht : t.1 = some x
  · right
    by_contra h
    have ha : ∀ y ∈ N x, W b y = periodicEnds s p a b y := by
      intro y hy
      by_contra hn
      exact h ⟨y,hy,ht,W,hW,b,hn⟩
    have hp := hl x _ _ ha
    unfold periodicEnds at hp
    apply hb
    simp only [ht,heatRing,Function.update_self,hp]
  · left
    refine ⟨W,hW,b,?_⟩
    cases hv : t.1 with
    | none => rw [hv] at hb; exact hb
    | some y =>
      have hn : x ≠ y := by rintro rfl; exact ht hv
      rw [hv] at hb
      simp only [heatRing, Function.update_of_ne hn] at hb
      exact hb

theorem exterior_binomial [Fintype A]
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsize : (Fintype.card A:ℝ)*δ ≤ 1)
    (N : A → Finset A) (D : ℕ) (hdegree : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (n : ℕ) (x : A) (hx : depth x = 0) :
    wordEvent (tossMass A s δ) n (exteriorInfluence s p depth k x) ≤
      speedBin D true n k δ := by
  refine local_escape_binomial s id (fun y {_} => exteriorInfluence s p depth k y)
    hs h1 δ hδ hsize N depth D k hdegree hstep ?_ ?_ n k x (by omega)
  · rintro y hy a ⟨U,hU,b,hb⟩
    exact hb (hU y hy b)
  · exact fun {_} => exterior_step s p depth k N hl

end
end IsingStability.Stopped

