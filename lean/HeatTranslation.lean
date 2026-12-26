import HeatBath

/-!
# Translation invariance of the classical disagreement limit

An automorphism of the threshold rule commutes with the generator on
observables and hence with the full exponential. Torus translations are
implemented as two cyclic reflections in each coordinate.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section General
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pull an observable back along a relabelling of sites. -/
def permObs (e : V ≃ V) : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) where
  toFun f σ := f (σ ∘ e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun σ => continuous_apply (σ ∘ e)

theorem heatQ_commute (p : V → Spin V → ℝ) (e : V ≃ V)
    (hp : ∀ i σ, p i (σ ∘ e) = p (e i) σ) :
    Commute (heatQ p) (permObs e) := by
  apply ContinuousLinearMap.ext
  intro f
  funext σ
  change heatQ p (permObs e f) σ = heatQ p f (σ ∘ e)
  rw [heatQ_apply, heatQ_apply]
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hp]
  change _ = weigh (p (e i) σ) (fun b => f (Function.update σ (e i) b ∘ e)) - f (σ ∘ e)
  simp only [Function.update_comp_eq_of_injective σ e.injective]

/-- Both extremal starting configurations are fixed by every relabelling. -/
theorem heatGap_equiv (p : V → Spin V → ℝ) (e : V ≃ V)
    (hp : ∀ i σ, p i (σ ∘ e) = p (e i) σ) (T : ℝ) (x : V) :
    heatGap p T x = heatGap p T (e x) := by
  have hc := ((heatQ_commute p e hp).smul_left T).exp_left.eq
  have he (a : Bool) : evolveAt (heatQ p) T (spinObs (e x)) (fun _ => a) =
      evolveAt (heatQ p) T (spinObs x) (fun _ => a) :=
    congrArg (fun M : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) => M (spinObs x) (fun _ => a)) hc
  unfold heatGap
  rw [he, he]

end General

variable {d b : ℕ}

/-- The cyclic reflection t ↦ k − t modulo b, written using natural numbers. -/
def cyclicReflect (k t : Fin b) : Fin b :=
  if _h : t.val ≤ k.val then ⟨k.val - t.val, by omega⟩ else ⟨b + k.val - t.val, by omega⟩

theorem cyclicReflect_value (k t : Fin b) :
    (cyclicReflect k t).val + t.val = k.val ∨
    (cyclicReflect k t).val + t.val = b + k.val := by
  unfold cyclicReflect
  split_ifs <;> simp only <;> omega

theorem cyclicReflect_twice (k t : Fin b) : cyclicReflect k (cyclicReflect k t) = t := by
  have h₁ := cyclicReflect_value k t
  have h₂ := cyclicReflect_value k (cyclicReflect k t)
  apply Fin.ext
  omega

theorem cyclicReflect_edge (k u v : Fin b) :
    coordEdge u v ↔ coordEdge (cyclicReflect k u) (cyclicReflect k v) := by
  unfold coordEdge coordGap cyclicReflect
  split_ifs <;> simp only at * <;> omega

def cyclicShift (x o : Fin b) : Fin b ≃ Fin b where
  toFun t := cyclicReflect o (cyclicReflect x t)
  invFun t := cyclicReflect x (cyclicReflect o t)
  left_inv t := by simp only [cyclicReflect_twice]
  right_inv t := by simp only [cyclicReflect_twice]

theorem cyclicShift_here (x o : Fin b) : cyclicShift x o x = o := by
  change cyclicReflect o (cyclicReflect x x) = o
  apply Fin.ext
  simp [cyclicReflect]

theorem cyclicShift_edge (x o u v : Fin b) :
    coordEdge u v ↔ coordEdge (cyclicShift x o u) (cyclicShift x o v) :=
  (cyclicReflect_edge x u v).trans (cyclicReflect_edge o _ _)

def torusTranslation (x o : TorusSite d b) : TorusSite d b ≃ TorusSite d b :=
  Equiv.piCongrRight fun i => cyclicShift (x i) (o i)

theorem torusTranslation_here (x o : TorusSite d b) : torusTranslation x o x = o :=
  funext fun i => cyclicShift_here (x i) (o i)

theorem torusTranslation_nbr (x o i j : TorusSite d b) :
    j ∈ torusNbr i ↔ torusTranslation x o j ∈ torusNbr (torusTranslation x o i) := by
  rw [mem_torusNbr, mem_torusNbr]
  apply exists_congr
  intro k
  apply and_congr (cyclicShift_edge (x k) (o k) (i k) (j k))
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  exact (cyclicShift (x a) (o a)).injective.eq_iff.symm

theorem torusProb_translation (x o : TorusSite d b) (J h β : ℝ)
    (i : TorusSite d b) (σ : Spin (TorusSite d b)) :
    torusProb J h β i (σ ∘ torusTranslation x o) =
      torusProb J h β (torusTranslation x o i) σ := by
  unfold torusProb graphField
  have hs : ∑ j ∈ torusNbr i, spinSign ((σ ∘ torusTranslation x o) j) =
      ∑ j ∈ torusNbr (torusTranslation x o i), spinSign (σ j) :=
    Finset.sum_equiv (torusTranslation x o) (torusTranslation_nbr x o i) (fun _ _ => rfl)
  rw [hs]

/-- Equation (2.4) has the same half-difference of means at every site. -/
theorem heatGap_torus (_hb : 3 ≤ b) (J h β T : ℝ) (x o : TorusSite d b) :
    heatGap (torusProb J h β) T x = heatGap (torusProb J h β) T o := by
  have hh := heatGap_equiv (torusProb J h β) (torusTranslation x o)
    (torusProb_translation x o J h β) T x
  rwa [torusTranslation_here] at hh

end
end IsingStability.Stopped
