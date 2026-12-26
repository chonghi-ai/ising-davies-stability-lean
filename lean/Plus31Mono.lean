import Plus31Map

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

open Filter Topology

theorem plus_mono (d : ℕ) {R t : ℕ} (ht : t ≤ R) {K : ℝ} (hK : 0 ≤ K) (h : ℝ) :
    cubeMean d K h 1 R true ≤ cubeMean d K h 1 t true := by
  let p := frozenProb K h 1 (phaseCube d t) (fun _ => true)
  let q := frozenProb K h 1 (phaseCube d R) (fun _ => true)
  have ho : ∀ i x y, (∀ j, y (nest d ht j) ≤ x j) → q (nest d ht i) y ≤ p i x := by
    intro i x y hxy
    unfold p q
    rw [← cubeProb_frozen,← cubeProb_frozen,cubeProb,cubeProb,nest_embed]
    exact (phaseReset_attractive K h 1 hK zero_le_one _ _ _ (nest_patch ht hxy)).1
  have hq := thinMean_limit K h 1 (phaseCube d R) (fun _ => true) (phaseOrigin d R) (by omega) true
  have hp := thinMean_limit K h 1 (phaseCube d t) (fun _ => true) (phaseOrigin d t) (by omega) true
  refine le_of_tendsto_of_tendsto hq hp ?_
  filter_upwards [eventually_ge_atTop 0] with u hu
  have hi := thin_heat_order (nest d ht) p q (frozenProb_mem _ _ _ _ _)
    (frozenProb_mem _ _ _ _ _) ho (phaseOrigin d t) u hu
  rw [nest_origin] at hi
  exact hi

theorem minus_mono (d : ℕ) {R t : ℕ} (ht : t ≤ R) {K : ℝ} (hK : 0 ≤ K) (h : ℝ) :
    cubeMean d K h 1 t false ≤ cubeMean d K h 1 R false := by
  have he := plus_mono d ht hK (-h)
  rw [show true = (!false) by rfl, cubeMean_swap,cubeMean_swap,neg_le_neg_iff] at he
  exact he

theorem spread_mono (d : ℕ) {R t : ℕ} (ht : t ≤ R) {K : ℝ} (hK : 0 ≤ K) (h : ℝ) :
    cubeSpread d K h 1 R ≤ cubeSpread d K h 1 t :=
  sub_le_sub (plus_mono d ht hK h) (minus_mono d ht hK h)

theorem plus_bound (d r : ℕ) {K h : ℝ} (hk : 0 ≤ K) (hh : 0 ≤ h) :
    cubeMean d K h 1 r true - free d r K h ≤ ((2*(r:ℝ)+3)^d)*rate h r := by
  refine (plus_free d r hk hh).trans (mul_le_mul_of_nonneg_right ?_ (rate_pos _ _).le)
  have hp := Finset.card_le_univ (shell d r)
  rw [Fintype.card_coe] at hp
  have ht := hp.trans (Finset.card_le_univ _)
  rw [torusSite_card] at ht
  exact_mod_cast ht

end
end IsingStability.Stopped.Susc.Free.Light
