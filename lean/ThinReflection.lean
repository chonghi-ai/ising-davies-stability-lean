import FrozenMarkov

/-! # Stationary spin reflection by conjugating the two frozen generators -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

def thinReflect {V : Type} : Spin V ≃ Spin V where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

theorem thinReflect_twice {V : Type} (x : Spin V) : thinReflect (thinReflect x) = x :=
  thinReflect.left_inv x

theorem thinReflect_update {V : Type} [DecidableEq V] (x : Spin V) (i : V) (b : Bool) :
    thinReflect (Function.update x i b) = Function.update (thinReflect x) i (!b) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [thinReflect]
  simp [thinReflect,Function.update_of_ne h]

theorem thinReflect_heat {V : Type} [DecidableEq V] [Fintype V] (p q : V → Spin V → ℝ)
    (hf : ∀ i x, p i (thinReflect x) = 1 - q i x) (f : Spin V → ℝ) (x : Spin V) :
    heatQ p f (thinReflect x) = heatQ q (f ∘ thinReflect) x := by
  rw [heatQ_apply,heatQ_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weigh,hf,Function.comp_apply,thinReflect_update,Bool.not_true,Bool.not_false,
    smul_eq_mul]
  ring

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))
variable (υ : Spin (TorusSite d L)) (hl : 3 ≤ L)
    (hf : ∀ i x, frozenProb J h β I τ i (thinReflect x) = 1 - frozenProb J h β I υ i x)
include hl hf

theorem thinReflect_law :
    frozenGibbs J h β I υ ∘ thinReflect = frozenGibbs J h β I τ := by
  apply frozenGibbs_unique_generator J h β I τ hl
  · exact (thinReflect.sum_comp _).trans (frozenGibbs_sum _ _ _ _ _)
  intro f
  rw [← thinReflect.sum_comp]
  simp only [Function.comp_apply,thinReflect_twice,thinReflect_heat _ _ hf]
  exact frozenGibbs_generator J h β I υ hl _

theorem thinReflect_spin (c : ↥I) :
    (∑ x, frozenGibbs J h β I τ x * spinObs c x) =
    -(∑ x, frozenGibbs J h β I υ x * spinObs c x) := by
  rw [← thinReflect_law J h β I τ υ hl hf,← thinReflect.sum_comp,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : spinObs c (thinReflect x) = -spinObs c x := by
    change spinSign (!(x c)) = -spinSign (x c)
    cases x c <;> norm_num [spinSign]
  rw [Function.comp_apply,thinReflect_twice,he,mul_neg]

end
end IsingStability.Stopped

