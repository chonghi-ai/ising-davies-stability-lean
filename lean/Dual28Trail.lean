import Dual28Parity

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A B : Finset Bond} {n : ℕ} {c v : Cell} {d : Dir}

theorem erase_arc (h : arc c d ∈ A) (v : Cell) :
    parity (A.erase (arc c d)) v =
      (parity A v ^^ (decide (v = c) ^^ decide (v = next c d))) := by
  rw [← Finset.sdiff_singleton_eq_erase,parity_sdiff (Finset.singleton_subset_iff.mpr h),
    single_arc]

theorem trail_insert {w : List Dir} (hd : arc c d ∈ A)
    (hs : draw (next c d) w ⊆ A.erase (arc c d))
    (hc : (draw (next c d) w).card = w.length)
    (hl : Closed (A.erase (arc c d) \ draw (next c d) w)) :
    draw c (d::w) ⊆ A ∧ (draw c (d::w)).card = (d::w).length ∧
    Closed (A \ draw c (d::w)) := by
  have hn : arc c d ∉ draw (next c d) w := fun h => Finset.notMem_erase _ _ (hs h)
  refine ⟨?_,by simp [draw,Finset.card_insert_of_notMem hn,hc],?_⟩
  · rw [draw,Finset.insert_subset_iff]
    exact ⟨hd,hs.trans (Finset.erase_subset _ _)⟩
  have he : A \ draw c (d::w) = A.erase (arc c d) \ draw (next c d) w := by
    ext e
    simp [draw,Finset.mem_sdiff,Finset.mem_erase]
    tauto
  rwa [he]

theorem trail_aux {k : ℕ} (hk : A.card ≤ k) (r : Cell)
    (ho : ∀ v, parity A v = (decide (v = c) ^^ decide (v = r))) :
    ∃ w : List Dir, draw c w ⊆ A ∧ (draw c w).card = w.length ∧
      Closed (A \ draw c w) := by
  induction k generalizing A c with
  | zero =>
    refine ⟨[], by simp [draw], by simp [draw], ?_⟩
    have h : A = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [Closed,h,draw,parity,hit]
  | succ k ih =>
    by_cases he : c = r
    · subst c
      exact ⟨[], by simp [draw], by simp [draw],by simp [Closed,draw,ho]⟩
    obtain ⟨d,hd⟩ := parity_witness (show parity A c = true by simp [ho,he])
    have hk' : (A.erase (arc c d)).card ≤ k := by rw [Finset.card_erase_of_mem hd]; omega
    have ho' (v : Cell) : parity (A.erase (arc c d)) v =
        (decide (v = next c d) ^^ decide (v = r)) := by
      rw [erase_arc hd,ho]
      cases decide (v = c) <;> cases decide (v = next c d) <;> cases decide (v = r) <;> rfl
    obtain ⟨w,hs,hc,hl⟩ := ih hk' ho'
    exact ⟨d::w,trail_insert hd hs hc hl⟩

theorem closed_trail (ha : Closed A) (hd : arc c d ∈ A) :
    ∃ w : List Dir, 0 < w.length ∧ draw c w ⊆ A ∧ (draw c w).card = w.length ∧
      Closed (A \ draw c w) ∧ Closed (draw c w) := by
  have ho' (v : Cell) : parity (A.erase (arc c d)) v =
      (decide (v = next c d) ^^ decide (v = c)) := by
    rw [erase_arc hd,ha]
    cases decide (v = c) <;> cases decide (v = next c d) <;> rfl
  obtain ⟨w,hs,hc,hl⟩ := trail_aux le_rfl c ho'
  obtain ⟨hu,he,hg⟩ := trail_insert hd hs hc hl
  refine ⟨d::w,by simp,hu,he,hg,fun v => ?_⟩
  have hh := hg v
  simpa [parity_sdiff hu,ha v] using hh

end
end IsingStability.Stopped.Susc.Free.Pei
