import Minus31Ball

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {d R t : ℕ}

theorem degree (B : Finset (Vertex d R)) (hb : none ∉ B) :
    (∑ e ∈ H d R, ((if p0 e ∈ B then (1:ℝ) else 0) +
      (if q0 e ∈ B then 1 else 0))) = (2:ℝ)*d*B.card := by
  have ho := ghost_orient (d := d) (N := R)
    (fun x _ => if x ∈ B then (1:ℝ) else 0) (fun _ => ite_eq_right hb)
  rw [ho,Fintype.sum_prod_type]
  have he : (∑ i : ↥(cube d R), if some i ∈ B then (1:ℝ) else 0) = B.card := by
    have hv : (∑ i : Vertex d R, if i ∈ B then (1:ℝ) else 0) = B.card := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      simp
    rw [Fintype.sum_option] at hv
    simpa [hb] using hv
  change (∑ x : ↥(cube d R), ∑ _ : Fin d × Bool, if some x ∈ B then (1:ℝ) else 0) = _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,← Finset.mul_sum,he]
  push_cast
  ring

set_option maxHeartbeats 500000 in
theorem cut_bound {A : Finset (Label d R)} (ha : A ⊆ H d R) (ht : t < R) :
    (cut p0 q0 (block A t) A).card ≤
      (2*d)*((block A (t+1)).card - (block A t).card) := by
  let B := block A (t+1) \ block A t
  have hb : none ∉ B := fun h => exclude A _ (Finset.mem_sdiff.mp h).1
  have h : ((cut p0 q0 (block A t) A).card:ℝ) ≤ 2*d*B.card := by
    let D := cut p0 q0 (block A t) A
    have hd : D ⊆ H d R := Finset.Subset.trans (Finset.filter_subset _ _) ha
    have hu : (D.card:ℝ) = ∑ e ∈ H d R, if e ∈ D then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hd]
      simp
    rw [← degree B hb,hu]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hc : e ∈ D
    · obtain ⟨he,hne⟩ := Finset.mem_filter.mp hc
      obtain ⟨hp,hq⟩ := next he ht
      have hu : p0 e ∈ B ∨ q0 e ∈ B := by
        simp only [B,Finset.mem_sdiff]
        by_cases hi : p0 e ∈ block A t
        · exact Or.inr ⟨hp hi,fun hq' => hne ⟨fun _ => hq',fun _ => hi⟩⟩
        have hj : q0 e ∈ block A t := by
          by_contra h
          exact hne (iff_of_false hi h)
        exact Or.inl ⟨hq hj,hi⟩
      simp only [hc,↓reduceIte]
      rcases hu with hp'|hq'
      · rw [ite_eq_left hp']; split <;> norm_num
      rw [ite_eq_left hq']; split <;> norm_num
    rw [ite_eq_right hc]
    split_ifs <;> norm_num
  have he : B.card = (block A (t+1)).card - (block A t).card :=
    Finset.card_sdiff_of_subset (smaller A (Nat.le_succ _))
  rw [he] at h
  exact_mod_cast h

end
end IsingStability.Stopped.Susc.Free.SL.Minus

