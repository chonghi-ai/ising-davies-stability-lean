import MarkedLaw

/-!
# Coding the uniform mark

Use disjoint right-closed intervals on (0,1]. Replacing a raw mark in
its interval by the midpoint preserves all threshold decisions, also at
the right endpoint. The raw transcript may depend on the entire exterior.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable (s : Finset ℝ)

def clockCell (m : ↥s) : Set ℝ := Set.Ioc (Midpoint.left s m.val) m.val

theorem clockCell_le_iff {m : ↥s} {v r : ℝ} (hv : v ∈ clockCell s m) (hr : r ∈ s) :
    v ≤ r ↔ m.val ≤ r := by
  constructor
  · intro h
    by_contra! h'
    have hl : r ≤ Midpoint.left s m.val :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr,h'⟩))
    exact hv.1.not_ge (h.trans hl)
  · exact hv.2.trans

theorem clockCell_partition (h1 : 1 ∈ s) {v : ℝ} (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    ∃! m : ↥s, v ∈ clockCell s m := by
  let B := s.filter (v ≤ ·)
  have hb : B.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,hv.2⟩⟩
  let m : ↥s := ⟨B.min' hb, (Finset.mem_filter.mp (B.min'_mem hb)).1⟩
  have hm : v ∈ clockCell s m := by
    refine ⟨?_, (Finset.mem_filter.mp (B.min'_mem hb)).2⟩
    unfold Midpoint.left Midpoint.top
    apply (Finset.max'_lt_iff _ _).mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hv.1
    obtain ⟨hr',hlt⟩ := Finset.mem_filter.mp hr
    by_contra! h
    exact hlt.not_ge (B.min'_le _ (Finset.mem_filter.mpr ⟨hr',h⟩))
  refine ⟨m, hm, fun j hj => Subtype.ext (le_antisymm ?_ ?_)⟩
  · exact (clockCell_le_iff s hj m.property).mp hm.2
  · exact (clockCell_le_iff s hm j.property).mp hj.2

variable {A : Type} [DecidableEq A] (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ)

def rawHistory : {n : ℕ} → (Fin n → A) → (Fin n → ℝ) → (Bool → Spin A) → Prop
  | 0, _, _, U => ∀ x, depth x < k → ∀ b, U b x = b
  | n+1, u, v, U => ∃ W, rawHistory (n := n) (Fin.init u) (Fin.init v) W ∧
      ∀ x, depth x < k → ∀ b, U b x =
        heatRing p (some (u (Fin.last n))) (v (Fin.last n)) (W b) x

variable {n : ℕ}

def clockEncode (c : (Fin n → A) × (Fin n → ↥s)) : Fin n → Toss A s :=
  fun j => (some (c.1 j), c.2 j)

theorem rawHistory_iff_local (hp : ∀ i σ, p i σ ∈ s)
    (u : Fin n → A) (v : Fin n → ℝ) (m : Fin n → ↥s)
    (hm : ∀ j, v j ∈ clockCell s (m j)) (U : Bool → Spin A) :
    rawHistory p depth k u v U ↔ localHistory s p depth k (clockEncode s (u,m)) U := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    have hr (j : Fin (n+1)) (σ : Spin A) : heatRing p (some (u j)) (v j) σ =
        heatRing p (some (u j)) (Midpoint.mark s (m j).val) σ := by
      have h0 : 0 ≤ (m j).val :=
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _) :
          0 ≤ Midpoint.left s (m j).val).trans ((hm j).1.le.trans (hm j).2)
      unfold heatRing
      simp only [clockCell_le_iff s (hm j) (hp _ _),
        Midpoint.mark_le_iff s h0 (hp _ _)]
    rw [rawHistory, localHistory]
    apply exists_congr
    intro W
    rw [ih (Fin.init u) (Fin.init v) (Fin.init m) (fun j => hm j.castSucc) W]
    simp only [hr]
    rfl

end
end IsingStability.Stopped

