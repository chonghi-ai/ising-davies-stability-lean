import BDMatrixEnergy

/-! # Normalized weights at the target field and along the zero-field path -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section RealWeights

variable {U : Type} [Fintype U] [DecidableEq U]

def bdNormalize (w : Spin U → ℝ) (x : Spin U) : ℝ :=
  Real.exp (w x) / ∑ y, Real.exp (w y)

def bdExponent (M : Matrix U U ℝ) (b : ℝ) (f : U → ℝ) (x : Spin U) : ℝ :=
  -b/2 * ((spinSign ∘ x) ⬝ᵥ M.mulVec (spinSign ∘ x)) + f ⬝ᵥ (spinSign ∘ x)

def bdLaw (M : Matrix U U ℝ) (b : ℝ) (f : U → ℝ) : Spin U → ℝ :=
  bdNormalize (bdExponent M b f)

theorem bd_normalize_shift (w v : Spin U → ℝ) (a : ℝ) (h : ∀ x, w x = a + v x) :
    bdNormalize w = bdNormalize v := by
  have he (x : Spin U) : Real.exp (w x) = Real.exp a * Real.exp (v x) := by
    rw [h,Real.exp_add]
  funext x
  simp only [bdNormalize,he,← Finset.mul_sum,mul_div_mul_left _ _ (Real.exp_pos a).ne']

omit [DecidableEq U] in
theorem bd_spin_square (x : Spin U) : (spinSign ∘ x) ⬝ᵥ (spinSign ∘ x) = Fintype.card U := by
  have he (i : U) : (spinSign ∘ x) i * (spinSign ∘ x) i = 1 := by
    cases hi : x i <;> simp [spinSign,hi]
  simp only [dotProduct,he]
  simp

end RealWeights

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def bdExternal : ↥I → ℝ := β • bdSiteField J h I τ

def inducedZeroLaw (b : ℝ) : Spin ↥I → ℝ :=
  bdNormalize (fun x => -b * inducedEnergy J I 0 x)

theorem bd_induced_exponent (hJ : 0 ≤ J) (g : ↥I → ℝ) (x : Spin ↥I) :
    bdExponent (bdMatrix J I) ((1+4*d*J)*β) (β • g) x =
      -β/2 * (1+2*d*J) * I.card + -β * inducedEnergy J I g x := by
  have hp : 0 < 1+4*d*J := by positivity
  rw [bdExponent,bdMatrix_quadratic,bd_spin_square,Fintype.card_coe,smul_dotProduct,
    smul_eq_mul,bd_induced_quadratic]
  field_simp
  ring

theorem bdLaw_induced (hJ : 0 ≤ J) (g : ↥I → ℝ) :
    bdLaw (bdMatrix J I) ((1+4*d*J)*β) (β • g) =
      bdNormalize (fun x => -β * inducedEnergy J I g x) :=
  bd_normalize_shift _ _ _ (bd_induced_exponent J β I hJ g)

theorem frozenGibbs_bd (hl : 3 ≤ L) (hJ : 0 ≤ J) :
    frozenGibbs J h β I τ = bdLaw (bdMatrix J I) ((1+4*d*J)*β) (bdExternal J h β I τ) := by
  let g := bdSiteField J h I τ
  let y : Spin ↥I := fun _ => false
  rw [bdExternal,bdLaw_induced J β I hJ]
  refine bd_normalize_shift (fun x => -β * frozenEnergy J h I τ x) _
    (-β * (frozenEnergy J h I τ y - inducedEnergy J I g y)) ?_
  intro x
  dsimp only [g]
  rw [← bd_frozen_energy_shift J h I τ hl x y]
  ring

theorem bdLaw_zero_field (hJ : 0 ≤ J) (s : ℝ) :
    bdLaw (bdMatrix J I) s 0 = inducedZeroLaw J I (s/(1+4*d*J)) := by
  have hp : 0 < 1+4*d*J := by positivity
  have he := bdLaw_induced J (s/(1+4*d*J)) I hJ 0
  rw [smul_zero,mul_div_cancel₀ _ hp.ne'] at he
  exact he

theorem bd_temperature (hJ : 0 ≤ J) {s : ℝ} (hs : s ∈ Set.Icc 0 ((1+4*d*J)*β)) :
    s/(1+4*d*J) ∈ Set.Icc 0 β := by
  have hp : 0 < 1+4*d*J := by positivity
  exact ⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr (by rw [mul_comm β]; exact hs.2)⟩

end
end IsingStability.Stopped

