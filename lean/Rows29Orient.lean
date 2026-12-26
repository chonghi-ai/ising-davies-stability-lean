import Rows29Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {V : Type} [Fintype V]

def ahead (S : Finset V) (a b : V) : Prop :=
  (a ∈ S ∧ b ∉ S) ∨ ((a ∈ S ↔ b ∈ S) ∧ Fintype.equivFin V a < Fintype.equivFin V b)

open Classical in
def halfEdges (S : Finset V) (D : Finset (V × V)) :=
  D.filter fun e => ahead S e.1 e.2

open Classical in
theorem mem_halfEdges {S : Finset V} {D : Finset (V × V)} (e : V × V) :
    e ∈ halfEdges S D ↔ e ∈ D ∧ ahead S e.1 e.2 := Finset.mem_filter

theorem flip_ahead (S : Finset V) (a b : V) (hne : a ≠ b) :
    ahead S b a ↔ ¬ ahead S a b := by
  have hh := (Fintype.equivFin V).injective.ne hne
  unfold ahead
  rcases lt_or_gt_of_ne hh with h|h
  · simp only [h,not_lt_of_ge h.le]; tauto
  · simp only [h,not_lt_of_ge h.le]; tauto

theorem half_corr [DecidableEq V] (S : Finset V) (D : Finset (V × V))
    (hs : ∀ e ∈ D, e.swap ∈ D) (hn : ∀ e ∈ D, e.1 ≠ e.2)
    (K : ℝ) (a b : V) :
    corr Prod.fst Prod.snd K (halfEdges S D) a b = pair K D a b := by
  classical
  have hw (x : Spin V) : logWt Prod.fst Prod.snd K (halfEdges S D) x = field K D x := by
    let f (e : V × V) := K * (spinSign (x e.1) * spinSign (x e.2))
    have hh : ∑ e ∈ halfEdges S D, f e = ∑ e ∈ D.filter (fun e => ¬ahead S e.1 e.2), f e := by
      refine Finset.sum_bij (fun e _ => e.swap) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨hd,ha⟩ := (mem_halfEdges e).mp he
        exact Finset.mem_filter.mpr ⟨hs e hd,fun h => (flip_ahead _ _ _ (hn e hd)).mp h ha⟩
      · exact fun _ _ _ _ he => Prod.swap_injective he
      · rintro ⟨u,v⟩ he
        obtain ⟨hd,ha⟩ := Finset.mem_filter.mp he
        exact ⟨(v,u),(mem_halfEdges _).mpr ⟨hs _ hd,(flip_ahead _ _ _ (hn _ hd)).mpr ha⟩,rfl⟩
      · rintro ⟨u,v⟩ _
        exact congrArg (K * ·) (mul_comm _ _)
    have ha : (∑ e ∈ halfEdges S D, f e) + (∑ e ∈ halfEdges S D, f e) = ∑ e ∈ D, f e := by
      conv_lhs => rhs; rw [hh]
      exact Finset.sum_filter_add_sum_filter_not D _ f
    have hb : field K D x = (∑ e ∈ D, f e)/2 := by
      rw [field,Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by unfold f; ring
    rw [hb]
    change (∑ e ∈ halfEdges S D, f e) = _
    linarith
  simp only [corr,pair,hw]

end
end IsingStability.Stopped.Susc.Free.SL
