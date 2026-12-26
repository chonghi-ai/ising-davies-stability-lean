import HeatBath
import InfluenceMax

/-!
# From a count of plus spins to arbitrary pairs of configurations

The finite sum on the right is the number of disagreements, with weight one
at each differing neighbour. This form lets the same estimate be summed over
sites and averaged over the marks.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} {d b : ℕ}

def plusCount (S : Finset V) (σ : Spin V) : ℕ := (S.filter (fun k => σ k = true)).card

theorem plusCount_as_sum (S : Finset V) (σ : Spin V) :
    (plusCount S σ : ℝ) = ∑ k ∈ S, if σ k then (1:ℝ) else 0 := by
  simp [plusCount]

theorem plusCount_bound (S : Finset V) (σ τ : Spin V) :
    |(plusCount S σ : ℝ) - (plusCount S τ : ℝ)| ≤
      ∑ k ∈ S, if σ k ≠ τ k then (1:ℝ) else 0 := by
  rw [plusCount_as_sum, plusCount_as_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro k _
  cases σ k <;> cases τ k <;> norm_num

theorem plusCount_spinSign (S : Finset V) (σ : Spin V) :
    ∑ k ∈ S, spinSign (σ k) = 2 * (plusCount S σ : ℝ) - S.card := by
  calc
    _ = ∑ k ∈ S, (2 * (if σ k then (1:ℝ) else 0) - 1) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      cases σ k <;> norm_num [spinSign]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← plusCount_as_sum]
      simp

theorem graphProb_count (N : V → Finset V) (J h β : ℝ) (x : V)
    (hc : (N x).card = 2*d) (σ : Spin V) :
    isingProb β (graphField N J h x σ) = plusProbCount d J h β (plusCount (N x) σ) := by
  simp only [graphField, plusCount_spinSign, hc, plusProbCount, Nat.cast_mul, Nat.cast_ofNat]

theorem graph_influence_max (N : V → Finset V) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (x : V) (hc : (N x).card = 2*d) (σ τ : Spin V) :
    |isingProb β (graphField N J h x σ) - isingProb β (graphField N J h x τ)| ≤
      influenceMax d J h β * ∑ k ∈ N x, (if σ k ≠ τ k then (1:ℝ) else 0) := by
  have hcount (ρ : Spin V) : plusCount (N x) ρ ≤ 2*d :=
    le_trans (Finset.card_filter_le _ _) hc.le
  rw [graphProb_count N J h β x hc, graphProb_count N J h β x hc]
  exact (plusProbCount_abs J h β hJ hβ (hcount σ) (hcount τ)).trans
    (mul_le_mul_of_nonneg_left (plusCount_bound _ _ _) (influenceMax_nonneg _ _ _ _))

theorem torus_influence_max (hb : 3 ≤ b) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (x : TorusSite d b) (σ τ : Spin (TorusSite d b)) :
    |torusProb J h β x σ - torusProb J h β x τ| ≤
      influenceMax d J h β * ∑ k ∈ torusNbr x, (if σ k ≠ τ k then (1:ℝ) else 0) :=
  graph_influence_max torusNbr J h β hJ hβ x (torusNbr_card hb x) σ τ

theorem torus_influence (hb : 3 ≤ b) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (x : TorusSite d b) (σ τ : Spin (TorusSite d b)) :
    |torusProb J h β x σ - torusProb J h β x τ| ≤
      Real.tanh (β*J) * ∑ k ∈ torusNbr x, (if σ k ≠ τ k then (1:ℝ) else 0) := by
  apply (torus_influence_max hb J h β hJ hβ x σ τ).trans
  apply mul_le_mul_of_nonneg_right (influenceMax_le d J h β hJ hβ)
  exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

theorem torus_influence_zero (hb : 3 ≤ b) (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (x : TorusSite d b) (σ τ : Spin (TorusSite d b)) :
    |torusProb J 0 β x σ - torusProb J 0 β x τ| ≤
      (Real.tanh (2*β*J)/2) * ∑ k ∈ torusNbr x, (if σ k ≠ τ k then (1:ℝ) else 0) := by
  have hm := torus_influence_max hb J 0 β hJ hβ x σ τ
  rcases d.eq_zero_or_pos with he | hd
  · have hn : torusNbr x = ∅ := Finset.card_eq_zero.mp (by rw [torusNbr_card hb, he, mul_zero])
    simpa [hn] using hm
  rwa [influenceMax_zero hd J β hJ hβ] at hm

theorem influence_line_rate (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    2 * influenceMax 1 J 0 β = Real.tanh (2*β*J) := by
  rw [influenceMax_zero (le_refl 1) J β hJ hβ]
  ring

theorem influence_line_lt_one (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    2 * influenceMax 1 J 0 β < 1 := by
  rw [influence_line_rate J β hJ hβ]
  exact Real.tanh_lt_one _

theorem influence_plane_lt_one (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    4 * influenceMax 2 J 0 β < 1 ↔ β*J < Real.log 3 / 4 := by
  rw [influenceMax_zero (by decide : 1 ≤ 2) J β hJ hβ, ← influence_plane_iff,
    ← mul_assoc]
  ring_nf

end
end IsingStability.Stopped

