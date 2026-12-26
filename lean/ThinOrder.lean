import PhaseMean

/-! # Nested boxes by common marks and unused clock labels -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
  (e : A ↪ B) (p : A → Spin A → ℝ) (q : B → Spin B → ℝ)
  (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i x, q i x ∈ Set.Icc (0:ℝ) 1)
  (hcmp : ∀ i x y, (∀ j, y (e j) ≤ x j) → q (e i) y ≤ p i x)

theorem thinBins_valid (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ i x, q i x ∈ Set.Icc (0:ℝ) 1) :
    ∀ u ∈ heatThresholds p ∪ heatThresholds q, u ∈ Set.Icc (0:ℝ) 1 := by
  intro u hu
  exact (Finset.mem_union.mp hu).elim (heatThresholds_bounds p hp _) (heatThresholds_bounds q hq _)

include hcmp

omit [Fintype A] [Fintype B] in
theorem thin_word_order (s : Finset ℝ) {k : ℕ} (a : Fin k → Toss B s) (i : A) :
    clockRun (Function.Embedding.refl B) s q a true (e i) ≤ clockRun e s p a true i := by
  let f := Function.Embedding.refl B
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨⟨t,a⟩,rfl⟩ := (Fin.snocEquiv (n := k) (fun _ => Toss B s)).surjective a
    change clockRun f s q (Fin.snoc a t) true (e i) ≤ clockRun e s p (Fin.snoc a t) true i
    by_cases ht : t.1 = some (e i)
    · rw [clockRun_snoc,clockRun_snoc,ht,clockSite_hit e,
        show clockSite f (some (e i)) = some (e i) from clockSite_hit f (e i)]
      simp only [heatRing,Function.update_self,Bool.le_iff_imp,decide_eq_true_eq]
      exact fun hu => hu.trans (hcmp i _ _ (ih a))
    rw [clockRun_skip e s p i t a ht,clockRun_skip f s q (e i) t a ht]
    exact ih a i

include hp hq in
theorem thin_heat_order (c : A) (t : ℝ) (ht : 0 ≤ t) :
    evolveAt (heatQ q) t (spinObs (e c)) (fun _ => true) ≤
    evolveAt (heatQ p) t (spinObs c) (fun _ => true) := by
  let s := heatThresholds p ∪ heatThresholds q
  have hs := thinBins_valid p q hp hq
  have h1 : 1 ∈ s := Finset.mem_union_left _ (heatThresholds_one _)
  let f := Function.Embedding.refl B
  have hP := clock_spin_limit e s p hs h1
    (fun i x => Finset.mem_union_left _ (heatThresholds_mem p i x)) t ht c true
  have hQ := clock_spin_limit f s q hs h1
    (fun i x => Finset.mem_union_right _ (heatThresholds_mem q i x)) t ht (e c) true
  refine le_of_tendsto_of_tendsto hQ hP ?_
  filter_upwards [eventual_word_law B s hs h1 t ht] with k hk
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (spinSign_mono (thin_word_order e p q hcmp s a c)) (hk.2.2.1 a)

end
end IsingStability.Stopped

