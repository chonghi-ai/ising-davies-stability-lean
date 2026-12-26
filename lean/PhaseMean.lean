import TorusPair

/-!
# Separate limits for the two extremal spin means

The common clock mismatch from the torus comparison controls either
signed marginal, with oscillation two for the spin observable.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

section
variable {A B V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype V]
    (e : A ↪ V) (f : B ↪ V) (s : Finset ℝ) (p : A → Spin A → ℝ)
    (q : B → Spin B → ℝ) (φ : A → B)

theorem clock_spin_limit (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i σ, p i σ ∈ s) (T : ℝ) (hT : 0 ≤ T) (x : A) (b : Bool) :
    Tendsto (fun n : ℕ => ∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a *
      spinSign (clockRun e s p a b x)) atTop
      (𝓝 (evolveAt (heatQ p) T (spinObs x) (fun _ => b))) := by
  have hc : Continuous (fun Q : (Spin A → ℝ) →L[ℝ] (Spin A → ℝ) =>
      Q (spinObs x) (fun _ => b)) :=
    (continuous_apply _).comp (continuous_id.clm_apply continuous_const)
  refine (hc.continuousAt.tendsto.comp (euler_limit (heatQ p) T hT)).congr' ?_
  filter_upwards with n
  exact (projected_mean e s p hs h1 hp (T/n) n (spinObs x) (fun _ => b)).symm

omit [Fintype A] [Fintype B] in
theorem clock_spin_error (w : Toss V s → ℝ) (hw : ∀ t, 0 ≤ w t) (n : ℕ) (x : A) (b : Bool) :
    |(∑ a : Fin n → Toss V s, wordMass w a * spinSign (clockRun e s p a b x)) -
    (∑ a : Fin n → Toss V s, wordMass w a * spinSign (clockRun f s q a b (φ x)))| ≤
    2 * wordEvent w n (clockMismatch e f s p q φ x) := by
  rw [wordEvent, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (wordMass_nonneg _ hw a),mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (wordMass_nonneg _ hw a)
  by_cases h : clockRun e s p a b x = clockRun f s q a b (φ x)
  · rw [h,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (eventFlag_nonneg _)
  · have he : clockMismatch e f s p q φ x a := ⟨b,h⟩
    rw [show eventFlag (clockMismatch e f s p q φ x a) = 1 from ite_eq_left he]
    unfold spinSign
    split <;> split <;> norm_num

theorem spin_mean_compare
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i σ, p i σ ∈ s) (hq : ∀ i τ, q i τ ∈ s)
    (N : A → Finset A) (depth : A → ℕ) (d R : ℕ) (hd : 0 < d) (hR : 1 ≤ R)
    (hdegree : ∀ x, (N x).card ≤ 2*d)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (he : ∀ x, depth x < R → e x = f (φ x))
    (hl : ∀ x, depth x < R → ∀ σ τ, (∀ y ∈ N x, σ y = τ (φ y)) → p x σ = q (φ x) τ)
    (x : A) (hx : depth x = 0) (T : ℝ) (hT : 0 ≤ T) (b : Bool) :
    |evolveAt (heatQ p) T (spinObs x) (fun _ => b) -
      evolveAt (heatQ q) T (spinObs (φ x)) (fun _ => b)| ≤
      2 * (speedTerm d R T / (↑(2*d) : ℝ)) := by
  have hL := clock_spin_limit e s p hs h1 hp T hT x b
  have hR' := clock_spin_limit f s q hs h1 hq T hT (φ x) b
  refine le_of_tendsto (hL.sub hR').abs ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hδ : 0 ≤ T/n := by positivity
  have hw := tossMass_nonneg V s hs hδ hn.2.1
  have hb := mismatch_binomial e f s p q φ hs h1 _ hδ hn.2.1 N depth (2*d) R
    hdegree hstep he hl n R x (by omega)
  obtain ⟨ℓ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  exact (clock_spin_error e f s p q φ _ hw n x b).trans
    (mul_le_mul_of_nonneg_left (hb.trans (speedBin_back_le d n ℓ T hT hd)) (by norm_num))

end
end
end IsingStability.Stopped
