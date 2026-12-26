import BallIndex
import ChartFlow
import SupportPatch

/-!
# Retained perturbations in global coordinates

Changing the spin basis sends the tensor extension of each retained
term to its extension on the original support. This identifies the
entire cut perturbation with a filtered sum in the global algebra, with
no assumption on how different supports intersect.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Classical
noncomputable section

section Cut
variable {X A : Type} (δ : X → ℕ) (R : ℕ) (P : A → X → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]

theorem depthChart_patch (a : Kept δ R P)
    (x : Basis3 (CoreAt δ R) (LayersAt δ R) (ExteriorAt δ R))
    (u : Spin {i // P a.val i}) :
    ballChart (depthChart δ R) (x.1, supportPatch (outsideSupport δ R P a) x.2
      (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool) u)) =
    supportPatch (P a.val) (ballChart (depthChart δ R) x) u := by
  funext i
  obtain ⟨v, rfl⟩ := (depthChart δ R).surjective i
  rw [ballChart_apply, Equiv.symm_apply_apply]
  cases v with
  | inl k =>
    have hn : ¬ P a.val (depthChart δ R (.inl k)) := by
      intro hp
      have h := a.property _ hp
      cases k with
      | inl c =>
        change R < δ c.val at h
        have := c.property
        omega
      | inr s => exact (not_lt_of_ge s.property.2) h
    rw [supportPatch_neg _ _ _ _ hn, ballChart_inside, chart_inside]
  | inr e =>
    change supportPatch (outsideSupport δ R P a) x.2 _ e =
      supportPatch (P a.val) (ballChart (depthChart δ R) x) u e.val
    by_cases h : P a.val e.val
    · rw [supportPatch_pos _ _ _ _ h,
        supportPatch_pos _ _ _ _ (show outsideSupport δ R P a e from h)]
      rfl
    · rw [supportPatch_neg _ _ _ _ h,
        supportPatch_neg _ _ _ _ (show ¬ outsideSupport δ R P a e from h)]
      change _ = ballChart (depthChart δ R) x (depthChart δ R (.inr e))
      rw [ballChart_apply, Equiv.symm_apply_apply]
      rfl

omit [∀ a, DecidablePred (P a)] in
theorem depthChart_restrict (a : Kept δ R P)
    (x : Basis3 (CoreAt δ R) (LayersAt δ R) (ExteriorAt δ R)) :
    (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool)).symm
      (fun i => x.2 i.val) =
      fun i : {k // P a.val k} => ballChart (depthChart δ R) x i.val := by
  funext i
  let e : ExteriorAt δ R := ⟨i.val, a.property _ i.property⟩
  change x.2 e = ballChart (depthChart δ R) x (depthChart δ R (.inr e))
  rw [ballChart_apply, Equiv.symm_apply_apply]
  rfl

theorem outsideTerm_chart (a : Kept δ R P) (M : Block (Spin X))
    (x y : Basis3 (CoreAt δ R) (LayersAt δ R) (ExteriorAt δ R)) :
    onSupport (outsideSupport δ R P a) (outsideTerm δ R P K a)
      (Matrix.of fun σ τ => M (ballChart (depthChart δ R) (x.1,σ))
        (ballChart (depthChart δ R) (y.1,τ))) x.2 y.2 =
    onSupport (P a.val) (K a.val) M
      (ballChart (depthChart δ R) x) (ballChart (depthChart δ R) y) := by
  rw [onSupport_patch, onSupport_patch, outsideTerm, relabelOp_eval, relabelBlock_apply,
    depthChart_restrict, depthChart_restrict]
  suffices he : ∀ (N : Block (Spin {e // outsideSupport δ R P a e})),
      relabelBlock (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool)).symm N =
        Matrix.of (fun u v => N (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool) u)
          (Equiv.arrowCongr (supportChange δ R P a) (Equiv.refl Bool) v)) by
    rw [he]
    simp only [Matrix.of_apply, depthChart_patch]
  intro N
  rfl

def liftOutside : EndBlock (Spin (ExteriorAt δ R)) →ₗ[ℝ] EndBlock (Spin X) where
  toFun D := relabelOp (ballChart (depthChart δ R)) (coreTensor (onExterior D))
  map_add' _ _ := by ext M i j; rfl
  map_smul' _ _ := by ext M i j; rfl

theorem liftOutside_term (a : Kept δ R P) :
    liftOutside δ R (onSupport (outsideSupport δ R P a) (outsideTerm δ R P K a)) =
      onSupport (P a.val) (K a.val) := by
  ext M σ τ
  obtain ⟨x, rfl⟩ := (ballChart (depthChart δ R)).surjective σ
  obtain ⟨y, rfl⟩ := (ballChart (depthChart δ R)).surjective τ
  change relabelOp (ballChart (depthChart δ R)) _ M _ _ = _
  rw [relabelOp_eval, relabelBlock_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact outsideTerm_chart δ R P K a M x y

end Cut

section Torus

variable {d L : ℕ} (j : TorusSite d L) (R : ℕ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop)

def outsideTerms : Finset A :=
  Finset.univ.filter (Survives (torusDepth j) R P)

theorem outsideTerms_iff_survives (a : A) :
    a ∈ outsideTerms j R P ↔ Survives (torusDepth j) R P a := by
  simp only [outsideTerms, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_outsideTerms (a : A) :
    a ∈ outsideTerms j R P ↔ ∀ x ∈ geoBall j R, ¬ P a x := by
  simp only [outsideTerms_iff_survives, survives_iff, mem_geoBall]
  exact ⟨fun h x hx hp => h ⟨x,hp,hx⟩, fun h ⟨x,hp,hx⟩ => h x hx hp⟩

theorem relabel_torus_perturbation
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)] (ε : ℝ) :
    relabelOp (torusChart j R)
      (coreTensor (onExterior (cutPerturbation (torusDepth j) R P K ε))) =
      ε • ∑ a ∈ outsideTerms j R P, onSupport (P a) (K a) := by
  change liftOutside (torusDepth j) R (cutPerturbation (torusDepth j) R P K ε) = _
  rw [cutPerturbation, localRetained, retained, map_smul, map_sum]
  apply congrArg (ε • ·)
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _
    exact (outsideTerms_iff_survives j R P a.val).mpr a.property
  · intro a _ a' _ he
    exact Subtype.ext he
  · intro a ha
    exact ⟨⟨a,(outsideTerms_iff_survives j R P a).mp ha⟩, Finset.mem_univ _, rfl⟩
  · intro a _
    exact liftOutside_term (torusDepth j) R P K a

end Torus

end
end IsingStability.Stopped
