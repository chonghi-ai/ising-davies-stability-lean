import SuscIncrease
import SuscCritical

/-! # Finite zero-field systems ordered by inclusion of directed bonds -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

variable {V : Type} [Fintype V] [DecidableEq V] {K : ℝ}

/-- Both orientations are included for each undirected edge. -/
def field (K : ℝ) (E : Finset (V × V)) (x : Spin V) :=
  ∑ p ∈ E, K/2 * (spinSign (x p.1) * spinSign (x p.2))

def pair (K : ℝ) (E : Finset (V × V)) (i j : V) :=
  (∑ x, (spinSign (x i) * spinSign (x j)) * Real.exp (field K E x)) /
    (∑ x, Real.exp (field K E x))

theorem field_twin (hK : 0 ≤ K) (E : Finset (V × V)) : Twin (field K E) :=
  twin_sum E (fun p x => K/2 * (spinSign (x p.1) * spinSign (x p.2)))
    fun p _ => twin_term ((sign_at p.1).mul (sign_at p.2)) (by positivity)

theorem pair_nonneg (hK : 0 ≤ K) (E : Finset (V × V)) (i j : V) :
    0 ≤ pair K E i j := by
  have ht : Twin (fun x => field K E x / 2) := by
    refine Eq.mpr (congrArg Twin ?_) (field_twin (show 0 ≤ K/2 by positivity) E)
    funext x
    rw [field,field,Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  exact div_nonneg (positive_half ht _ ((sign_at i).mul (sign_at j)))
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem pair_le_one (K : ℝ) (E : Finset (V × V)) (i j : V) :
    pair K E i j ≤ 1 := by
  rw [pair,div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty),one_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (Real.exp_pos _).le ?_
  rcases ((sign_at i).mul (sign_at j)).1 x with h|h <;> linarith

theorem pair_insert (hK : 0 ≤ K) (E : Finset (V × V)) (i j : V) (p : V × V) :
    pair K E i j ≤ pair K (insert p E) i j := by
  by_cases hp : p ∈ E
  · rw [Finset.insert_eq_of_mem hp]
  have he (x) : field K (insert p E) x =
      field K E x + K/2 * (spinSign (x p.1) * spinSign (x p.2)) := by
    rw [field,Finset.sum_insert hp,add_comm,field]
  simp only [pair,he]
  exact add_interaction (field_twin hK E) ((sign_at i).mul (sign_at j))
    ((sign_at p.1).mul (sign_at p.2)) (by positivity)

theorem pair_mono (hK : 0 ≤ K) {E F : Finset (V × V)} (hs : E ⊆ F) (i j : V) :
    pair K E i j ≤ pair K F i j := by
  suffices h : ∀ S : Finset (V × V), pair K E i j ≤ pair K (S ∪ E) i j by
    simpa only [Finset.union_eq_left.mpr hs] using h F
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S _ ih =>
    rw [Finset.insert_union]
    exact ih.trans (pair_insert hK _ i j p)

end Susc.Free
end
end IsingStability.Stopped
