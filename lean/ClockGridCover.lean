import ClockGridNull

/-! # A length-null set cannot fill any positive interval -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

theorem finite_length {X : Type} (a w : X → ℝ) (hn : ∀ x, 0 ≤ w x)
    (u : ℝ) (s : Finset X) (l : ℝ) (hc : Set.Icc l u ⊆ ⋃ x ∈ s, Set.Ioo (a x) (a x + w x)) :
    u - l ≤ ∑ x ∈ s, w x := by
  classical
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases lt_or_ge u l with h|h
    · exact (sub_nonpos.mpr h.le).trans (Finset.sum_nonneg (fun i _ => hn i))
    obtain ⟨x,hx,hl,hr⟩ := Set.mem_iUnion₂.mp (hc (Set.left_mem_Icc.mpr h))
    have hsub : Set.Icc (a x + w x) u ⊆ ⋃ y ∈ s.erase x, Set.Ioo (a y) (a y + w y) := by
      intro z hz
      obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hc ⟨hr.le.trans hz.1,hz.2⟩)
      have hne : y ≠ x := by
        intro he
        subst y
        exact hy'.2.not_ge hz.1
      exact Set.mem_iUnion₂.mpr ⟨y,Finset.mem_erase.mpr ⟨hne,hy⟩,hy'⟩
    have hu := ih (s.erase x) (Finset.erase_ssubset hx) (a x + w x) hsub
    rw [← Finset.add_sum_erase s w hx]
    linarith

theorem Null.avoids {E : Seed → Prop} (hn : Null E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ t : Seed, a ≤ t.val ∧ t.val ≤ b ∧ ¬ E t := by
  have hδ : 0 < (b-a)/3 := by linarith
  obtain ⟨X,hX,u,w,hw,hws,hwe,hc⟩ := hn _ hδ
  cases nonempty_encodable X
  obtain ⟨δ,hp,c,hs,he⟩ := posSumOfEncodable hδ X
  by_contra! h
  let v (x : X) := u x - δ x
  let W (x : X) := w x + δ x
  have hU : Set.Icc a b ⊆ ⋃ x, Set.Ioo (v x) (v x + W x) := by
    intro y hy
    let t : Seed := ⟨y,ha.trans hy.1,hy.2.trans_lt hb⟩
    obtain ⟨x,h1,h2⟩ := hc t (h t hy.1 hy.2)
    refine Set.mem_iUnion.mpr ⟨x,?_,?_⟩
    · exact (sub_lt_self _ (hp x)).trans_le h1
    change (t.val : ℝ) < u x - δ x + (w x + δ x)
    linarith
  obtain ⟨s,hsub⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) hU
  have hw' : ∀ x, 0 ≤ W x := fun x => add_nonneg (hw x) (hp x).le
  have hb' := (finite_length v W hw' b s a hsub).trans
    ((hws.hasSum.add hs).summable.sum_le_tsum s (fun i _ => hw' i))
  have hm := (hws.hasSum.add hs).tsum_eq
  exact (show b-a > (∑' i, w i) + c by linarith).not_ge (hb'.trans_eq hm)

end ClockGrid
end
end IsingStability.Stopped

