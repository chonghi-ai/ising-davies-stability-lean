import PathDefs

/-!
# Shared-mark sandwich on the backward cone

Only neighbours of the selected site enter the threshold comparison.
An unmatched comparison update can still change a comparison spin, but
is invisible on a cone contained in the core. Transfer across the common
flow requires equality of the two core labels only.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V : Type}

/-- Restricted monotonicity suffices even if labels outside the neighbourhood
are completely unrelated. -/
theorem pBall_mono_nbr (g : ShellGraph C S E) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (i : Inner g) (x y : Label C S)
    (hxy : ∀ k ∈ innerNbr g i, bit k x ≤ bit k y) :
    pBall g J h β i x ≤ pBall g J h β i y := by
  apply isingProb_mono hβ
  unfold ballField graphField
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hJ
  apply Finset.sum_le_sum
  rintro (k|e) hk
  · exact spinSign_mono (hxy k hk)
  · exact (inner_neighbours g i e hk).elim

theorem pBall_between (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)
    (i : Inner g) (lo hi : Spin V) (x : Label C S)
    (hx : betweenOn ψ (innerNbr g i) lo hi x) :
    q (ψ i.val) lo ≤ pBall g J h β i x ∧ pBall g J h β i x ≤ q (ψ i.val) hi := by
  rw [hq i lo, hq i hi]
  constructor
  · apply pBall_mono_nbr g J h β hJ hβ
    intro k hk
    rw [bit, Equiv.symm_apply_apply]
    exact (hx k hk).1
  · apply pBall_mono_nbr g J h β hJ hβ
    intro k hk
    conv_rhs => rw [bit, Equiv.symm_apply_apply]
    exact (hx k hk).2

theorem pairBetween_same_core (ψ : C ⊕ S ↪ V) (K : Set (C ⊕ S)) (hK : coreOnly K)
    (lo hi : Spin V) (x z : Live C S) (hxz : x.1 = z.1)
    (hx : pairBetween ψ K lo hi x) : pairBetween ψ K lo hi z := by
  rcases x with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  change a = c at hxz
  subst c
  constructor
  · rintro (k|s) hk
    · exact hx.1 (.inl k) hk
    · exact (hK s hk).elim
  · rintro (k|s) hk
    · exact hx.2 (.inl k) hk
    · exact (hK s hk).elim

variable [DecidableEq V]

/-- All core sites are interior. Hence a null or unmatched letter cannot
alter either extremal spin on a core-only cone. -/
theorem bit_sandwich_miss (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V)
    (q : V → Spin V → ℝ) (v : Option V) (hv : ∀ i : Inner g, v ≠ some (ψ i.val))
    (u : ℝ) (K : Set (C ⊕ S)) (hK : coreOnly K) (lo hi : Spin V)
    (x : Label C S) (hx : betweenOn ψ K lo hi x) :
    betweenOn ψ K (heatRing q v u lo) (heatRing q v u hi) x := by
  cases v with
  | none => exact hx
  | some v =>
    rintro (k|s) hk
    · have he : ψ (.inl k) ≠ v := by
        have h := g.core k
        exact fun hv' => hv ⟨.inl k, by omega⟩ (congrArg some hv'.symm)
      simp only [heatRing, Function.update_of_ne he]
      exact hx _ hk
    · exact (hK s hk).elim

theorem pair_sandwich_miss (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V)
    (q : V → Spin V → ℝ) (v : Option V) (hv : ∀ i : Inner g, v ≠ some (ψ i.val))
    (u : ℝ) (K : Set (C ⊕ S)) (hK : coreOnly K) (lo hi : Spin V)
    (x : Live C S) (hx : pairBetween ψ K lo hi x) :
    pairBetween ψ K (heatRing q v u lo) (heatRing q v u hi) x :=
  ⟨bit_sandwich_miss g ψ q v hv u K hK lo hi _ hx.1,
    bit_sandwich_miss g ψ q v hv u K hK lo hi _ hx.2⟩

variable [DecidableEq C] [DecidableEq S]

theorem bit_sandwich_step (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)
    (i : Inner g) (u : ℝ) (K : Set (C ⊕ S)) (lo hi : Spin V)
    (x : Label C S) (hx : betweenOn ψ (depend g (some i) K) lo hi x) :
    betweenOn ψ K (heatRing q (some (ψ i.val)) u lo) (heatRing q (some (ψ i.val)) u hi)
      (writeSpin i.val x (decide (u ≤ pBall g J h β i x))) := by
  intro k hk
  by_cases he : k = i.val
  · subst k
    obtain ⟨hl,hr⟩ := pBall_between g ψ J h β hJ hβ q hq i lo hi x
      (fun j hj => hx j (Or.inr ⟨hk,hj⟩))
    simp only [heatRing, Function.update_self, bit_write, Bool.le_iff_imp, decide_eq_true_eq]
    exact ⟨fun hu => hu.trans hl, fun hu => hu.trans hr⟩
  · have he' : ψ k ≠ ψ i.val := fun e => he (ψ.injective e)
    simp only [heatRing, bit, writeSpin_full, Function.update_of_ne he', Function.update_of_ne he]
    exact hx k (Or.inl hk)

theorem pair_sandwich_step (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V)
    (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (q : V → Spin V → ℝ) (hq : matchesBall g ψ (pBall g J h β) q)
    (i : Inner g) (u : ℝ) (K : Set (C ⊕ S)) (lo hi : Spin V)
    (x z : Live C S) (hx : pairBetween ψ (depend g (some i) K) lo hi x)
    (hz : markedPair (pBall g J h β i) (writeSpin i.val) u x = incl z) :
    pairBetween ψ K (heatRing q (some (ψ i.val)) u lo) (heatRing q (some (ψ i.val)) u hi) z := by
  unfold pairBetween
  rw [← hz]
  exact ⟨bit_sandwich_step g ψ J h β hJ hβ q hq i u K lo hi _ hx.1,
    bit_sandwich_step g ψ J h β hJ hβ q hq i u K lo hi _ hx.2⟩

end
end IsingStability.Stopped
