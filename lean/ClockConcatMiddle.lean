import ClockConcatMass

/-! # Cutting a local transcript at an observed intermediate spin pair

The observation at the cut determines all active spins. The exterior is free
in the original window semantics, and deleted exterior rings can change it.
The exact version fixes the entire interface including exterior coordinates.
Every local splice admits an exact interface with the same active spins. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} [DecidableEq A] [DecidableEq B] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (dA : A → ℕ) (k : ℕ)

def clockFollow (W : Bool → Spin A) :
    {n : ℕ} → (Fin n → Toss A s) → (Bool → Spin A) → Prop
  | 0, _, U => U = W
  | n+1, a, U => ∃ X, clockFollow W (n := n) (Fin.init a) X ∧
      ∀ x, dA x < k → ∀ b, U b x =
        heatRing p (a (Fin.last n)).1 (Midpoint.mark s (a (Fin.last n)).2.val) (X b) x

def clockContinue (W : Bool → Spin A) (r : ClockRecord A s) (U : Bool → Spin A) : Prop :=
  ∃ W', (∀ x, dA x < k → ∀ b, W' b x = W b x) ∧ clockFollow s p dA k W' (clockEncode s r.2) U

theorem clockFollow_append (W : Bool → Spin A) (r : ClockRecord A s) (i : A) (m : ↥s)
    (U : Bool → Spin A) :
    clockFollow s p dA k W (clockEncode s (clockAppend s r i m).2) U ↔
    ∃ X, clockFollow s p dA k W (clockEncode s r.2) X ∧
      ∀ x, dA x < k → ∀ b, U b x = heatRing p (some i) (Midpoint.mark s m.val) (X b) x := by
  rw [clockEncode_append,clockFollow, Fin.init_snoc, Fin.snoc_last]

theorem clockFollow_run (W : Bool → Spin A) (r : ClockRecord A s) :
    clockFollow s p dA k W (clockEncode s r.2)
      (fun b => heatRun p s (clockEncode s r.2) (W b)) := by
  refine clockRecord_induction s (fun z : ClockRecord A s =>
    clockFollow s p dA k W (clockEncode s z.2)
      (fun b => heatRun p s (clockEncode s z.2) (W b))) rfl ?_ r
  intro z ih i m
  rw [clockFollow_append]
  refine ⟨_,ih,fun x _ b => ?_⟩
  rw [clockEncode_append,heatRun_snoc]

theorem clockFollow_middle (a r : ClockRecord A s) (U : Bool → Spin A) :
    localHistory s p dA k (clockEncode s (clockConcat s a r).2) U ↔
      ∃ W, localHistory s p dA k (clockEncode s a.2) W ∧
        clockFollow s p dA k W (clockEncode s r.2) U := by
  revert U
  refine clockRecord_induction s (fun z : ClockRecord A s => ∀ U,
    localHistory s p dA k (clockEncode s (clockConcat s a z).2) U ↔
      ∃ W, localHistory s p dA k (clockEncode s a.2) W ∧
        clockFollow s p dA k W (clockEncode s z.2) U) ?_ ?_ r
  · intro U
    rw [clockConcat_empty]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨W,hW,h⟩ => (show U = W from h).symm ▸ hW⟩
  intro z ih i m U
  rw [clockConcat_append, clockEncode_append, localHistory_snoc]
  constructor
  · rintro ⟨X,hX,he⟩
    obtain ⟨W,hW,h⟩ := (ih X).mp hX
    exact ⟨W,hW,(clockFollow_append s p dA k W z i m U).mpr ⟨X,h,he⟩⟩
  · rintro ⟨W,hW,h⟩
    obtain ⟨X,hX,he⟩ := (clockFollow_append s p dA k W z i m U).mp h
    exact ⟨X,(ih X).mpr ⟨W,hW,hX⟩,he⟩

theorem clockContinue_join (a r : ClockRecord A s) (W U : Bool → Spin A)
    (hW : localHistory s p dA k (clockEncode s a.2) W) (h : clockContinue s p dA k W r U) :
    localHistory s p dA k (clockEncode s (clockConcat s a r).2) U := by
  obtain ⟨X,hX,h⟩ := h
  exact (clockFollow_middle s p dA k a r U).mpr
    ⟨X,clockStates_free s p dA k _ W X hW hX,h⟩

theorem clockContinue_append (W : Bool → Spin A) (r : ClockRecord A s) (i : A) (m : ↥s)
    (U : Bool → Spin A) :
    clockContinue s p dA k W (clockAppend s r i m) U ↔
    ∃ X, clockContinue s p dA k W r X ∧
      ∀ x, dA x < k → ∀ b, U b x = heatRing p (some i) (Midpoint.mark s m.val) (X b) x := by
  constructor
  · rintro ⟨Y,hY,hU⟩
    obtain ⟨X,hX,he⟩ := (clockFollow_append s p dA k Y r i m U).mp hU
    exact ⟨X,⟨Y,hY,hX⟩,he⟩
  · rintro ⟨X,⟨Y,hY,hX⟩,he⟩
    exact ⟨Y,hY,(clockFollow_append s p dA k Y r i m U).mpr ⟨X,hX,he⟩⟩

theorem clockContinue_free (W : Bool → Spin A) (r : ClockRecord A s) (U V : Bool → Spin A)
    (h : clockContinue s p dA k W r U)
    (hv : ∀ x, dA x < k → ∀ b, V b x = U b x) : clockContinue s p dA k W r V := by
  obtain ⟨X,hX,hu⟩ := h
  rcases r with ⟨n,u,m⟩
  cases n with
  | zero =>
    have he : U = X := hu
    subst X
    exact ⟨V,fun x hx b => (hv x hx b).trans (hX x hx b),rfl⟩
  | succ n =>
    obtain ⟨Y,hY,he⟩ := hu
    exact ⟨X,hX,Y,hY,fun x hx b => (hv x hx b).trans (he x hx b)⟩

theorem clockContinue_clip (e : A ↪ B) (q : B → Spin B → ℝ) (dB : B → ℕ) (l : ℕ)
    (hd : ∀ x, dA x < k → dB (e x) < l)
    (hp : ∀ x, dA x < k → ∀ σ, p x (σ ∘ e) = q (e x) σ)
    (W : Bool → Spin B) (r : ClockRecord B s) (U : Bool → Spin B)
    (h : clockContinue s q dB l W r U) :
    clockContinue s p dA k (fun b => W b ∘ e) (clockClip s e r) (fun b => U b ∘ e) := by
  revert U
  refine clockRecord_induction s (fun z : ClockRecord B s => ∀ U,
    clockContinue s q dB l W z U →
      clockContinue s p dA k (fun b => W b ∘ e) (clockClip s e z) (fun b => U b ∘ e)) ?_ ?_ r
  · rintro U ⟨X,hX,hU⟩
    have hu : U = X := hU
    subst X
    exact ⟨fun b => U b ∘ e,fun x hx b => hX _ (hd x hx) b,rfl⟩
  intro z ih i m U h
  obtain ⟨X,hX,he⟩ := (clockContinue_append s q dB l W z i m U).mp h
  have ht (x : A) (hx : dA x < k) (b : Bool) :
      U b (e x) = heatRing p (clockSite e (some i)) (Midpoint.mark s m.val) (X b ∘ e) x :=
    (he _ (hd x hx) b).trans (clockRead_update e p q dA k hp _ _ _ x hx)
  rw [clockClip_append]
  cases hv : clockSite e (some i) with
  | none =>
    simp only [hv] at ht
    exact clockContinue_free s p dA k _ _ _ _ (ih X hX) ht
  | some j =>
    simp only [hv] at ht
    exact (clockContinue_append s p dA k _ _ j m _).mpr ⟨_,ih X hX,ht⟩

end
end IsingStability.Stopped
