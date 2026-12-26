import HeatBath

/-!
# Binary reset rates on the integer lattice

The reset rates include the writes that leave the current spin unchanged.
Their sum is exactly one. The hypotheses below record a finite neighbour
list, translation covariance, uniform positivity and attractiveness.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev PhaseSite (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

def phaseMove (x : PhaseSite d) (k : Fin d × Bool) : PhaseSite d :=
  Function.update x k.1 (x k.1 + if k.2 then 1 else -1)

theorem phaseMove_add (x y : PhaseSite d) (k : Fin d × Bool) :
    phaseMove (x+y) k = phaseMove x k + y := by
  funext j
  by_cases h : j = k.1
  · subst j
    simp only [phaseMove, Function.update_self, Pi.add_apply]
    ring
  · simp [phaseMove,h]

theorem phaseMove_ne (x : PhaseSite d) (k : Fin d × Bool) : phaseMove x k ≠ x := by
  intro he
  have h := congrFun he k.1
  cases hk : k.2 <;> simp [phaseMove,hk] at h

theorem phaseMove_range (x : PhaseSite d) (k : Fin d × Bool) (j : Fin d) :
    |phaseMove x k j - x j| < 2 := by
  by_cases h : j = k.1
  · subst j
    cases hk : k.2 <;> norm_num [phaseMove,hk]
  · simp [phaseMove,h]

def phaseField (J h : ℝ) (x : PhaseSite d) (σ : Spin (PhaseSite d)) : ℝ :=
  J * (∑ k, spinSign (σ (phaseMove x k))) + h

def phaseReset (J h β : ℝ) (x : PhaseSite d) (σ : Spin (PhaseSite d)) (a : Bool) : ℝ :=
  let p := isingProb β (phaseField J h x σ)
  if a then p else 1-p

def phaseFloor (d : ℕ) (J h β : ℝ) : ℝ :=
  (1 + Real.exp (2*β*(2*(d:ℝ)*J+|h|)))⁻¹

variable (J h β : ℝ)

theorem phaseReset_sum (x : PhaseSite d) (σ : Spin (PhaseSite d)) :
    phaseReset J h β x σ true + phaseReset J h β x σ false = 1 := by
  simp [phaseReset]

theorem phaseReset_flip (x : PhaseSite d) (σ : Spin (PhaseSite d)) :
    phaseReset J h β x σ (!(σ x)) = isingRate β (isingLoss (σ x) (phaseField J h x σ)) := by
  rw [isingRate_loss]
  cases σ x <;> rfl

theorem phaseReset_local (x : PhaseSite d) (σ τ : Spin (PhaseSite d))
    (ha : ∀ k, σ (phaseMove x k) = τ (phaseMove x k)) (a : Bool) :
    phaseReset J h β x σ a = phaseReset J h β x τ a := by
  simp only [phaseReset,phaseField,ha]

theorem phaseReset_translate (x y : PhaseSite d) (σ : Spin (PhaseSite d)) (a : Bool) :
    phaseReset J h β (x+y) σ a = phaseReset J h β x (fun z => σ (z+y)) a := by
  simp only [phaseReset,phaseField,phaseMove_add]

theorem phaseField_bound (hJ : 0 ≤ J) (x : PhaseSite d) (σ : Spin (PhaseSite d)) :
    |phaseField J h x σ| ≤ 2*(d:ℝ)*J + |h| := by
  unfold phaseField
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  rw [abs_mul, abs_of_nonneg hJ, mul_comm J]
  apply mul_le_mul_of_nonneg_right _ hJ
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs (b : Bool) : |spinSign b| = 1 := by cases b <;> norm_num [spinSign]
  simp [hs,mul_comm]

theorem phaseReset_bound (hJ : 0 ≤ J) (hβ : 0 ≤ β) (x : PhaseSite d)
    (σ : Spin (PhaseSite d)) (a : Bool) :
    phaseFloor d J h β ≤ phaseReset J h β x σ a := by
  have hh := abs_le.mp (phaseField_bound J h hJ x σ)
  have hf : phaseFloor d J h β = isingProb β (-(2*(d:ℝ)*J+|h|)) := by
    unfold phaseFloor isingProb isingRate
    ring_nf
  rw [hf,phaseReset]
  cases a
  · change _ ≤ 1-isingRate β _
    rw [← isingRate_neg, ← mul_neg]
    exact isingProb_mono hβ (neg_le_neg hh.2)
  · exact isingProb_mono hβ hh.1

theorem phaseReset_attractive (hJ : 0 ≤ J) (hβ : 0 ≤ β) (x : PhaseSite d)
    (σ τ : Spin (PhaseSite d)) (ho : σ ≤ τ) :
    phaseReset J h β x σ true ≤ phaseReset J h β x τ true ∧
      phaseReset J h β x τ false ≤ phaseReset J h β x σ false := by
  have hle : isingProb β (phaseField J h x σ) ≤ isingProb β (phaseField J h x τ) :=
    isingProb_mono hβ (add_le_add_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => spinSign_mono (ho (phaseMove x k))) hJ) h)
  exact ⟨hle, sub_le_sub_left hle 1⟩

def MOResetConditions (d : ℕ) (J h β : ℝ) : Prop :=
  (∀ (x : PhaseSite d) σ τ, (∀ y, (∀ j, |y j - x j| < 2) → σ y = τ y) →
    ∀ a, phaseReset J h β x σ a = phaseReset J h β x τ a) ∧
  (∀ (x y : PhaseSite d) σ a,
    phaseReset J h β (x+y) σ a = phaseReset J h β x (fun z => σ (z+y)) a) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ (x : PhaseSite d) σ a, c < phaseReset J h β x σ a) ∧
  (∀ (x : PhaseSite d) σ τ, σ ≤ τ →
    phaseReset J h β x σ true ≤ phaseReset J h β x τ true ∧
      phaseReset J h β x τ false ≤ phaseReset J h β x σ false) ∧
  (∀ (x : PhaseSite d) σ, phaseReset J h β x σ true + phaseReset J h β x σ false = 1)

theorem phase_reset_conditions (d : ℕ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) : MOResetConditions d J h β := by
  have hp : 0 < phaseFloor d J h β := by unfold phaseFloor; positivity
  exact ⟨fun x σ τ he => phaseReset_local J h β x σ τ (fun k => he _ (phaseMove_range x k)),
    phaseReset_translate J h β, ⟨_,half_pos hp,fun x σ a =>
      (half_lt_self hp).trans_le (phaseReset_bound J h β hJ hβ x σ a)⟩,
    phaseReset_attractive J h β hJ hβ,phaseReset_sum J h β⟩

end
end IsingStability.Stopped
