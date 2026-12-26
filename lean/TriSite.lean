import TriCompact

/-! # The three-site torus forces strict loss on the full matrix unit ball -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)

theorem extremal_singleton (hJ : J ≠ 0) (hc : ∀ j, j ∈ closedNbr i) :
    ∀ σ, zeroBathLabel J h i σ = zeroBathLabel J h i (fun _ => true) →
      σ = fun _ => true := by
  intro σ he
  simp only [zeroBathLabel,Prod.mk.injEq,graphField,add_left_inj,mul_right_inj' hJ] at he
  have hs (j : TorusSite d L) (_ : j ∈ torusNbr i) : spinSign (σ j) ≤ spinSign true := by
    cases σ j <;> norm_num [spinSign]
  have hp := (Finset.sum_eq_sum_iff_of_le hs).mp he.2
  funext j
  rcases Finset.mem_insert.mp (hc j) with rfl|hj
  · exact he.1
  have hv := hp j hj
  cases hj' : σ j
  · rw [hj'] at hv
    norm_num [spinSign] at hv
  rfl

theorem strict_of_singleton (σ : Spin (TorusSite d L))
    (hx : ∀ τ, zeroBathLabel J h i τ = zeroBathLabel J h i σ → τ = σ)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ C < diamondSize (errorMap J h i t) ∧
      ∀ M, traceNorm (errorMap J h i t M) ≤ C * traceNorm M := by
  let r := Real.exp (-t/2)
  let s := zeroBathLabels J h i
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha : 0 < 1-r/2 := by linarith
  have hc : 0 < 1-(1-r/2)*(s.card:ℝ)⁻¹ := by
    have hu : (s.card:ℝ)⁻¹ ≤ 1 := zeroBath_recip _ (zeroBathLabels_pos J h i)
    linarith only [hr,mul_le_of_le_one_right ha.le hu]
  have hn : zeroBathLabel J h i (fullFlip i σ) ≠ zeroBathLabel J h i σ := by
    intro he
    have h := (zeroBathLabel_iff J h i _ _).mp he
    simpa [fullFlip] using h.1
  have he : diamondSize (errorMap J h i t) = r * cap s (1-r/2) (r/2) := by
    rw [errorMap,zeroBath_diamond_exact J h i t ht]
    dsimp only [r,cap,s]
    ring
  rw [he]
  exact strict_trace (zeroBathLabel J h i) s (fullFlip i) (zeroBathLabels_mem J h i)
    (fullFlip_involutive i) (zeroBath_own_label J h i) σ hx hn (1-r/2) (r/2) r ha
    (by positivity) hc hr _ (delta_site J h i t)

theorem triangle_cover (j : TorusSite 1 3) : ∀ k, k ∈ closedNbr j := by
  have he : closedNbr j = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ,torusSite_card,closedNbr_card le_rfl]
    norm_num
  simp [he]

theorem strict_all (j : TorusSite 1 3) (hJ : J ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ C < diamondSize (errorMap J h j t) ∧
      ∀ M, traceNorm (errorMap J h j t M) ≤ C * traceNorm M :=
  strict_of_singleton J h j _ (extremal_singleton J h j hJ (triangle_cover j)) t ht

theorem strict_size (j : TorusSite 1 3) (hJ : J ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    traceSize (errorMap J h j t) < diamondSize (errorMap J h j t) := by
  obtain ⟨C,h0,hc,hm⟩ := strict_all J h j hJ t ht
  exact (traceSize_le _ C h0 hm).trans_lt hc

theorem strict_ball (j : TorusSite 1 3) (hJ : J ≠ 0) (t : ℝ) (ht : 0 ≤ t)
    (M : Block (Spin (TorusSite 1 3))) (hm : traceNorm M ≤ 1) :
    traceNorm (errorMap J h j t M) < diamondSize (errorMap J h j t) := by
  obtain ⟨C,h0,hc,hu⟩ := strict_all J h j hJ t ht
  exact ((hu M).trans (mul_le_of_le_one_right h0 hm)).trans_lt hc

end Triangle
end
end IsingStability.Stopped
