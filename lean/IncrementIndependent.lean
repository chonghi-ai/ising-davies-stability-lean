import IncrementSplit

/-! # Independence for every finite disjoint family of real time intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


namespace Schedule
variable (S : Schedule d J h β) {I : Type} {a b : I → Span}

theorem disjoint_events (hd : 0 < d) (R : ℕ) (E : I → Record d J h β R → Prop)
    (s : Finset I) (hab : ∀ i ∈ s, a i ≤ b i) (hs : Separated a b s) :
    seedLaw {t | ∀ i ∈ s, E i (S.rings R (a i) (b i) t)} =
      ∏ i ∈ s, seedLaw {t | E i (S.rings R (a i) (b i) t)} := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨j,hj,hm⟩ := s.exists_max_image a h
    let k := s.erase j
    have sub : k ⊆ s := Finset.erase_subset _ _
    have ha : ∀ i ∈ k, a i ≤ b i := fun i hi => hab i (sub hi)
    have hk : Separated a b k := fun _ hi _ hl => hs (sub hi) (sub hl)
    have hep := ih k (Finset.erase_ssubset hj) ha hk
    have htest (t : Seed) : (∀ i ∈ s, E i (S.rings R (a i) (b i) t)) ↔
        (∀ i ∈ k, E i (S.rings R (a i) (b i) t)) ∧ E j (S.rings R (a j) (b j) t) := by
      refine ⟨fun hq => ⟨fun i hi => hq i (sub hi),hq j hj⟩,fun hq i hi => ?_⟩
      by_cases e : i = j
      · subst i; exact hq.2
      exact hq.1 i (Finset.mem_erase.mpr ⟨e,hi⟩)
    simp_rw [htest]
    rw [← Finset.prod_erase_mul _ _ hj,← hep]
    rcases (hab j hj).eq_or_lt with he|hp
    · rw [he]
      by_cases hz : E j (clockEmpty _)
      · simp [rings_refl,hz]
      simp [rings_refl,hz]
    exact S.split_last hd R E k j hp ha (fun i hi => last_before hs (sub hi) hj
      (Finset.mem_erase.mp hi).1 (hm i (sub hi)) hp)

end Schedule

end ClockGrid
end
end IsingStability.Stopped
