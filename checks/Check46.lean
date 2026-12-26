import Lemma46

open IsingStability.Stopped Filter
set_option autoImplicit false
set_option pp.proofs false

#print FiniteApproximation
#print tossMass
#print wordMass
#print coupledStep
#print meanGamma
#print disagreement
#print heatGap
#print uTorus
#check word_prefix_law
#check tossMass_site
#check eventual_word_law
#check markedGain_atom_good
#check markedGain_atom_bad
#check markedGain_average
#check killedGen_decomposition
#check blockFlow_liftCore
#check commonBlock_trace
#check route_miss
#check route_hit
#check coupledStep_mean
#check coupledStep_valid
#check gammaWord_snoc
#check gammaWord_valid
#check gamma_prefix_mean
#check branchProduct_mean
#check meanGamma_eq
#check product_power_bound
#check tangent_product_limit
#check split_limit
#check euler_limit
#check meanGamma_limit
#check meanGamma_apply_limit
#check heatRun_order
#check heatRun_mean
#check disagreement_eq
#check disagreement_mem
#check disagreement_limit
#check heatGap_torus
#check comparisonSite_injOn
#check comparisonSite_nbr
#check comparisonEmbedding_realizes
#check ballThresholds_mem
#check uTorus_mem
#check torus_disagreement_limit
#check finite_approximation_and_mass_balance
#check torus_finite_approximation_and_mass_balance

-- Zero time, zero inverse temperature, and constant observables.
example {V : Type} [Fintype V] [DecidableEq V] (p : V → Spin V → ℝ) (x : V) :
    heatGap p 0 x = 1 := by
  simp [heatGap, evolveAt_zero, spinObs, spinSign]

example (x : TorusSite 1 11) (J h : ℝ) (σ : Spin (TorusSite 1 11)) :
    torusProb J h 0 x σ = 1 / 2 := by
  simp [torusProb, isingProb, isingRate, one_div]
  norm_num

example {V : Type} [Fintype V] [DecidableEq V] (p : V → Spin V → ℝ)
    (r : ℝ) (σ : Spin V) : heatQ p (fun _ => r) σ = 0 := by
  rw [heatQ_apply]
  simp [weigh_const]

-- Different side lengths. The site at coordinate 10 is one step left of zero.
example : comparisonSite (b := 13) (by decide) (fun _ : Fin 1 => (0 : Fin 11))
    (fun _ => 10) = fun _ => 12 := by
  funext i
  change reduceCoord (b := 13) (by decide) (signedCoord (0 : Fin 11) 10) = 12
  decide

-- A three-site system assigns 1/5 to EACH site and 2/5 to doing nothing.
example (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) :
    (∑ x : ↥s, tossMass (Fin 3) s (1/5) (none,x)) = 2/5 := by
  rw [tossMass_site _ _ hs h1]
  norm_num

example (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (i : Fin 3) :
    (∑ x : ↥s, tossMass (Fin 3) s (1/5) (some i,x)) = 1/5 :=
  tossMass_site _ _ hs h1 _ _

example (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) :
    (∑ x : ↥s, tossMass (Fin 3) s (1/3) (none,x)) = 0 := by
  rw [tossMass_site _ _ hs h1]
  norm_num

-- Two chronological letters, testing the noncommutative order.
example {X Ω : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Ω → X →L[ℝ] X) (a : Fin 2 → Ω) : branchProduct B a = B (a 1) * B (a 0) := by
  rw [branchProduct_tail, branchProduct_tail, branchProduct_zero, one_mul]
  rfl

-- The empty coupled word is the identity even on a nonpositive input.
example {C S W I V : Type} [Fintype C] [Fintype S] [Fintype W]
    (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S) (ψ : I ↪ V)
    (s : Finset ℝ) (D : (S → Block W) →ₗ[ℝ] (S → Block W)) (δ : ℝ)
    (a : Fin 0 → Toss V s) (y : Good C S → Block W) :
    decodeB (gammaWord p put ψ s D δ a (encodeB y)) = y := by
  rw [gammaWord_zero]
  rfl

-- Instantiate the complete theorem on distinct tori, with an empty perturbation list.
section
variable (j : TorusSite 1 11)
#check torus_finite_approximation_and_mass_balance (b := 13) j 4 (by decide) (by decide)
  1 0 1 0 0 (fun (_ : Empty) _ => False) (fun a => a.elim)
  (by norm_num) (by norm_num) le_rfl le_rfl (fun a => a.elim) 1 (by norm_num)
end
-- For independent unbiased writes the full finite disagreement is (1-T/n)^n.
section
variable {d b : ℕ} (J h : ℝ) (x : TorusSite d b)

private theorem fair_spin :
    heatQ (torusProb J h 0) (spinObs x) = -spinObs x := by
  funext σ
  rw [heatQ_apply, Finset.sum_eq_single x]
  · have hp : torusProb J h 0 x σ = 1 / 2 := by
      simp [torusProb, isingProb, isingRate, one_div]
      norm_num
    simp [hp, weigh, spinObs, spinSign]
    norm_num
  · intro i _ hi
    simp [weigh, spinObs, Function.update_of_ne (Ne.symm hi)]
    ring
  · simp

private theorem fair_disagreement (T : ℝ) (n : ℕ) :
    let q := torusProb (d := d) (b := b) J h 0
    disagreement q (heatThresholds q) T x n = (1-T/n)^n := by
  let q := torusProb (d := d) (b := b) J h 0
  have he (k : ℕ) : ((1 + (T/n) • heatQ q)^k) (spinObs x) = ((1 - T/n)^k) • spinObs x := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      have he1 : (1 + (T/n) • heatQ q) (spinObs x) = (1 - T/n) • spinObs x := by
        change spinObs x + (T/n) • heatQ (torusProb J h 0) (spinObs x) = _
        rw [fair_spin, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
      rw [he1, map_smul, ih, smul_smul, pow_succ']
  have hm : ∀ i, Monotone (q i) := by
    intro i σ τ _
    simp [q, torusProb, isingProb, isingRate]
  change disagreement q _ _ _ _ = _
  rw [disagreement_eq q _ (heatThresholds_bounds _ (torusProb_mem J h 0))
    (heatThresholds_one _) (heatThresholds_mem _) hm, he]
  simp [spinObs, spinSign]

example (hb : 3 ≤ b) (hJ : 0 ≤ J) (T : ℝ) (hT : 0 ≤ T) (o : TorusSite d b) :
    uTorus d b hb J h 0 T = Real.exp (-T) := by
  have hl := torus_disagreement_limit hb J h 0 T hJ le_rfl hT o
  dsimp only at hl
  rw [funext (fair_disagreement J h o T)] at hl
  have hp := tangent_product_limit (E := ℝ) (by norm_num) (fun t => 1 - t) (-1)
    (by simp) (by simpa using (hasDerivAt_id' (0:ℝ)).const_sub 1) T hT
  rw [smul_eq_mul, mul_neg_one, ← Real.exp_eq_exp_ℝ] at hp
  exact tendsto_nhds_unique hl hp
end

#print axioms fair_spin
#print axioms fair_disagreement
