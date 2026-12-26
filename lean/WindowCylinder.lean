import GraphIdentification

/-!
# Canonical finite marked-clock approximations

The lower event requires every lawful exterior history to yield a
disagreement. The upper event requires at least one. Both are finite
word events, and we prove convergence without postulating a graphical
process, limiting law or coupling.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A : Type} [DecidableEq A] (s : Finset ℝ) (p : A → Spin A → ℝ)
    (depth : A → ℕ) (k : ℕ) (x : A)

def cylinderResponse (upper : Bool) (n : ℕ) (a : Fin n → Toss A s) : ℝ :=
  eventFlag (if upper then
    ∃ U, localHistory s p depth k a U ∧ U true x ≠ U false x
  else
    ∀ U, localHistory s p depth k a U → U true x ≠ U false x)

theorem cylinder_local (upper : Bool) :
    LocalResponse s p depth k x (cylinderResponse s p depth k x upper) := by
  intro n a
  constructor
  · have he (P : Prop) : eventFlag P ∈ Set.Icc (0:ℝ) 1 := by
      unfold eventFlag
      split <;> simp
    exact he _
  intro v hv
  let U := periodicEnds s p a
  have hu : localHistory s p depth k a U := periodic_history s p depth k a
  by_cases h : U true x ≠ U false x
  · have hv1 : v = 1 := (hv U hu).symm.trans (ite_eq_left h)
    have hall : ∀ W, localHistory s p depth k a W → W true x ≠ W false x := by
      intro W hw
      by_contra hn
      have := hv W hw
      simp [eventFlag,hn,hv1] at this
    rw [hv1]
    exact ite_eq_left (by split; exact ⟨U,hu,h⟩; exact hall)
  · have hv0 : v = 0 := (hv U hu).symm.trans (ite_eq_right h)
    have hno : ¬ ∃ W, localHistory s p depth k a W ∧ W true x ≠ W false x := by
      rintro ⟨W,hw,he⟩
      have := hv W hw
      simp [eventFlag,he,hv0] at this
    rw [hv0]
    exact ite_eq_right (by split; exact hno; exact fun hall => h (hall U hu))

variable [Fintype A]

theorem response_series (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (t : ℝ) (ht : 0 ≤ t) (z : ∀ n : ℕ, (Fin n → Toss A s) → ℝ)
    (hz : LocalResponse s p depth k x z) :
    let r := (Fintype.card A:ℝ)
    Summable (fun n => poissonWeight (r*t) n * wordResponse s z (1/r) n) := by
  intro r
  have : Nonempty A := ⟨x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div, div_self hr.ne']
  have hw := tossMass_nonneg A s hs (by positivity : 0 ≤ 1/r) hsize
  have hp := poisson_weight_nonneg (r*t) (mul_nonneg hr.le ht)
  refine Summable.of_nonneg_of_le ?_ ?_ (poisson_weight_sum (r*t)).summable
  · intro n
    exact mul_nonneg (hp n) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (wordMass_nonneg _ hw a) (hz n a).1.1)
  · intro n
    apply mul_le_of_le_one_right (hp n)
    exact (Finset.sum_le_sum fun a _ => mul_le_of_le_one_right
      (wordMass_nonneg _ hw a) (hz n a).1.2).trans_eq
      (wordMass_total _ (tossMass_total A s hs h1 (1/r)) n)

def cylinderMean (upper : Bool) (t : ℝ) : ℝ :=
  let r := (Fintype.card A:ℝ)
  ∑' n, poissonWeight (r*t) n * wordResponse s
    (cylinderResponse s p depth k x upper) (1/r) n

theorem cylinder_window (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (upper : Bool) (t : ℝ) (ht : 0 ≤ t) :
    MarkedWindow s p depth k x t (cylinderMean s p depth k x upper t) :=
  let hz := cylinder_local s p depth k x upper
  ⟨_, hz, (response_series s p depth k x hs h1 t ht _ hz).hasSum⟩

def finiteGraphic (d : ℕ) (J h β : ℝ) (upper : Bool) (t : ℝ) (R : ℕ) : ℝ :=
  let b := 2*R+3
  let o : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
  let q := torusProb (d := d) (b := b) J h β
  cylinderMean (heatThresholds q) q (torusDepth o) (R+1) o upper t

theorem finite_graphic_limit {d : ℕ} (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (upper : Bool) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (finiteGraphic d J h β upper t) atTop (𝓝 (uInfinity d J h β t)) := by
  apply window_limit hd J h β hJ hβ t ht
  intro R _
  exact cylinder_window _ _ _ _ _ (heatThresholds_bounds _ (torusProb_mem J h β))
    (heatThresholds_one _) upper t ht

end
end IsingStability.Stopped

