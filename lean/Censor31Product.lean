import Censor31Atom
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (p : ℝ)

def hit (b : Bool) (t : ℝ) : ℝ :=
  p + ((if b then 1 else 0) - p) * Real.exp (-t)

def hits (t : ℝ) (x : Spin A) := ∏ i, hit p (x i) t

omit [Fintype A] [DecidableEq A] in
theorem hit_deriv (b : Bool) (t : ℝ) : HasDerivAt (hit p b) (p - hit p b t) t := by
  have he : HasDerivAt (fun s => Real.exp (-s)) (-1 * Real.exp (-t)) t := by
    simpa only [Real.exp_eq_exp_ℝ,smul_eq_mul,mul_neg_one] using hasDerivAt_exp_smul_const' (-1:ℝ) t
  apply ((he.const_mul ((if b then 1 else 0) - p)).const_add p).congr_deriv
  unfold hit
  ring

omit [DecidableEq A] in
theorem hits_zero : hits (A := A) p 0 = Pi.single (fun _ => true) 1 := by
  funext x
  rw [Pi.single_apply]
  by_cases hx : x = (fun _ => true)
  · subst x
    simp [hits,hit]
  rw [ite_eq_right hx]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hit,hi]

theorem hits_deriv (t : ℝ) : HasDerivAt (hits (A := A) p)
    (heatQ (fun _ _ => p) (hits p t)) t := by
  refine (show HasDerivAt (hits (A := A) p) (heatQ (fun _ _ => p) (hits p t)) t ↔
      ∀ x, HasDerivAt (fun s => hits p s x)
        (heatQ (fun _ _ => p) (hits p t) x) t from hasFDerivAtFilter_pi').mpr ?_
  intro x
  apply (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hit_deriv p (x i) t)).congr_deriv
  rw [heatQ_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  let R := ∏ j ∈ Finset.univ.erase i, hit p (x j) t
  have hu (b : Bool) : hits p t (Function.update x i b) = R * hit p b t := by
    unfold hits
    rw [← Finset.prod_erase_mul _ _ hi, Function.update_self]
    exact congrArg (· * hit p b t) (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  have hv : hits p t x = R * hit p (x i) t := (Finset.prod_erase_mul _ _ hi).symm
  simp only [weigh,hu,hv,smul_eq_mul]
  change R * (p - hit p (x i) t) = _
  simp only [hit,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem hits_solution (t : ℝ) :
    evolveAt (heatQ (fun _ : A => fun _ => p)) t (Pi.single (fun _ => true) 1) = hits p t := by
  let Q := heatQ (fun _ : A => fun _ => p)
  let F := fun s => evolveAt Q (t-s) (hits p s)
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have ha := (hasDerivAt_exp_smul_const Q (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    apply (ha.clm_apply (hits_deriv p s)).congr_deriv
    change (-1:ℝ) • evolveAt Q (t-s) (Q (hits p s)) + evolveAt Q (t-s) (Q (hits p s)) = _
    rw [neg_one_smul, neg_add_cancel]
  have he : F 0 = F t := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 0 t
  simpa only [F,Q,sub_self,sub_zero,evolveAt_zero,hits_zero] using he

theorem hits_exact (A : Type) [Fintype A] [DecidableEq A] (t : ℝ) :
    evolveAt (heatQ (fun _ : A => fun _ => p)) t
      (Pi.single (fun _ => true) 1) (fun _ => false) =
        (p * (1 - Real.exp (-t))) ^ Fintype.card A := by
  rw [hits_solution]
  simp only [hits,Finset.prod_const,Finset.card_univ]
  congr 1
  simp only [hit,Bool.false_eq_true,ite_false]
  ring

theorem hits_lower (hp : p ∈ Set.Icc (0:ℝ) 1)
    (q : A → Spin A → ℝ) (hq : ∀ i x, q i x ∈ Set.Icc (0:ℝ) 1)
    (hle : ∀ i x, p ≤ q i x) (x : Spin A) :
    (p * (1 - Real.exp (-1))) ^ Fintype.card A ≤
      evolveAt (heatQ q) 1 (Pi.single (fun _ => true) 1) x := by
  let low := fun (_ : A) (_ : Spin A) => p
  let s := heatThresholds low ∪ heatThresholds q
  have hs : ∀ z ∈ s, z ∈ Set.Icc (0:ℝ) 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact heatThresholds_bounds low (fun _ _ => hp) z hz
    exact heatThresholds_bounds q hq z hz
  have h1 : 1 ∈ s := Finset.mem_union_left _ (heatThresholds_one low)
  have hh (i y) : low i y ∈ s := Finset.mem_union_left _ (heatThresholds_mem low i y)
  have hk (i y) : q i y ∈ s := Finset.mem_union_right _ (heatThresholds_mem q i y)
  rw [← hits_exact]
  exact le_of_tendsto_of_tendsto (topMass_limit low s hs h1 hh (fun _ => false))
    (topMass_limit q s hs h1 hk x) (topMass_le _ _ (fun i y _ => hle i y) s hs h1 x)

def resetMass (d : ℕ) (J h β : ℝ) (n : ℕ) :=
  (isingProb β (-(2 * d * J + |h|)) * (1 - Real.exp (-1))) ^ n

theorem resetMass_pos (d : ℕ) (J h β : ℝ) (n : ℕ) :
    0 < resetMass d J h β n := by
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact pow_pos (mul_pos (isingRate_pos _ _) (sub_pos.mpr he)) n

theorem resetMass_le {d L : ℕ} (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (x : Spin ↥I) :
    resetMass d J h β I.card ≤ frozenKernel J h β I τ 1 x (fun _ => true) := by
  unfold resetMass
  rw [← Fintype.card_coe I]
  refine hits_lower _ (isingProb_mem _ _) (frozenProb J h β I τ)
    (frozenProb_mem _ _ _ _ _) ?_ x
  intro i y
  have he := graphField_abs torusNbr h hJ i.val
    (supportPatch (fun k => k ∈ I) τ y)
  rw [torusNbr_card hl,Nat.cast_mul,Nat.cast_ofNat] at he
  exact isingProb_mono hb (abs_le.mp he).1

end
end IsingStability.Stopped.Censor
