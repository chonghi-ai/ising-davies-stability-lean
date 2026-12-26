import SuscForm
import SuscRay

/-! # Poincaré inequality for the actual forward spectral gap -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def embed (f : Spin (TorusSite d L) → ℝ) := fun x =>
  Real.sqrt (gibbsProb J 0 β x) * f x

theorem embed_dot (g f : Spin (TorusSite d L) → ℝ) :
    embed J β g ⬝ᵥ embed J β f = ∑ x, gibbsProb J 0 β x * g x * f x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [embed, ← mul_assoc]
  rw [mul_right_comm _ (g x),← pow_two,Real.sq_sqrt (gibbsProb_pos _ _ _ _).le]

theorem onto (v : Spin (TorusSite d L) → ℝ) :
    ∃ g, v = embed J β g := by
  refine ⟨fun x => v x / Real.sqrt (gibbsProb J 0 β x),?_⟩
  funext x
  exact (mul_div_cancel₀ (v x) (Real.sqrt_pos.mpr (gibbsProb_pos _ _ _ _)).ne').symm

include hl

theorem matrix_action (f : Spin (TorusSite d L) → ℝ) :
    reversibleMatrix d L J β *ᵥ embed J β f = embed J β (-heatQ (torusProb J 0 β) f) := by
  have he : embed J β (embed J β f) = (fun x => gibbsProb J 0 β x * f x) := by
    funext x
    simp only [embed,← mul_assoc, ← pow_two,Real.sq_sqrt (gibbsProb_pos _ _ _ _).le]
  funext x
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (gibbsProb_pos J 0 β x)).ne'
  rw [reversible_forward]
  change mswNegForward d L (β*J) (embed J β (embed J β f)) x = _
  rw [he,msw_conjugate hl]
  simp only [embed,Pi.neg_apply, ← mul_assoc, ← pow_two,
    Real.sq_sqrt (gibbsProb_pos _ _ _ _).le,mul_neg,neg_mul]

theorem quadratic (f : Spin (TorusSite d L) → ℝ) :
    embed J β f ⬝ᵥ (reversibleMatrix d L J β *ᵥ embed J β f) = energy J β f := by
  rw [matrix_action hl,embed_dot,energy_eq hl]
  rfl

theorem low_mode (r : ℝ) (hr : r < mswSpectralGap d L (β*J)) (v : Spin (TorusSite d L) → ℝ)
    (hv : v ≠ 0) (he : reversibleMatrix d L J β *ᵥ v = r • v) : r ≤ 0 := by
  by_contra! hp
  apply hr.not_ge
  refine (msw_gap_least d hl J β).2 ⟨hp,Module.End.hasEigenvalue_iff.mpr ?_⟩
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hv
  have hn : embed J β v ≠ 0 := Function.ne_iff.mpr ⟨y,
    mul_ne_zero (Real.sqrt_pos.mpr (gibbsProb_pos _ _ _ _)).ne' hy⟩
  have hw : embed J β v ∈ (mswNegForward d L (β*J)).eigenspace r := by
    apply Module.End.mem_eigenspace_iff.mpr
    funext x
    unfold embed
    rw [← reversible_forward,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  intro ha
  rw [ha] at hw
  exact hn hw

theorem poincare (f : Spin (TorusSite d L) → ℝ)
    (h0 : ∑ x, gibbsProb J 0 β x * f x = 0) :
    mswSpectralGap d L (β*J) * (∑ x, gibbsProb J 0 β x * f x ^ 2) ≤ energy J β f := by
  have hh : ∑ x, gibbsProb J 0 β x * f x ^ 2 = embed J β f ⬝ᵥ embed J β f := by
    simp only [embed_dot,pow_two,mul_assoc]
  rw [hh,← quadratic hl]
  apply rayleigh (reversible_symmetric hl J β)
  intro r hr v hv he
  have hr' := low_mode hl J β r hr v hv he
  obtain ⟨g,rfl⟩ := onto J β v
  have hn : energy J β g ≤ 0 := by
    rw [← quadratic hl,he,dotProduct_smul,smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hr'
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [embed_dot]
  let z : Spin (TorusSite d L) := fun _ => true
  calc
    _ = ∑ x, g z * (gibbsProb J 0 β x * f x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [energy_const J β g hn x z]
      ring
    _ = 0 := by rw [← Finset.mul_sum,h0,mul_zero]

end Susc
end
end IsingStability.Stopped

namespace IsingStability.Stopped
noncomputable section
namespace Susc
variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def magnet (x : Spin (TorusSite d L)) := ∑ i, spinSign (x i)

def invert (d L : ℕ) : Spin (TorusSite d L) ≃ Spin (TorusSite d L) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem invert_sign (x : Spin (TorusSite d L)) (i : TorusSite d L) :
    spinSign (invert d L x i) = -spinSign (x i) := by
  change spinSign (!(x i)) = _
  cases x i <;> norm_num [spinSign]

theorem invert_mag (x : Spin (TorusSite d L)) :
    magnet (invert d L x) = -magnet x := by
  simp only [magnet,invert_sign,Finset.sum_neg_distrib]

theorem invert_gibbs (x : Spin (TorusSite d L)) :
    gibbsProb J 0 β (invert d L x) = gibbsProb J 0 β x := by
  simp only [gibbsProb,torus_energy_formula,invert_sign,neg_mul_neg,zero_mul]

theorem magnet_mean (d L : ℕ) :
    ∑ x : Spin (TorusSite d L), gibbsProb J 0 β x * magnet x = 0 := by
  have h := Equiv.sum_comp (invert d L) (fun x => gibbsProb J 0 β x * magnet x)
  simp only [invert_mag,invert_gibbs,mul_neg,Finset.sum_neg_distrib] at h
  linarith

theorem jump (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    (magnet (fullFlip i x) - magnet x)^2 = 4 := by
  rw [magnet,magnet,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · change (spinSign (Function.update x i (!(x i)) i) - spinSign (x i))^2 = _
    rw [Function.update_self]
    cases x i <;> norm_num [spinSign]
  · intro k _ hk
    exact sub_eq_zero.mpr (congrArg spinSign (Function.update_of_ne hk _ _))
  · simp

def moment (d L : ℕ) (J β : ℝ) :=
  ∑ x : Spin (TorusSite d L), gibbsProb J 0 β x * magnet x ^ 2

def volume (d L : ℕ) : ℝ := ↑(L^d : ℕ)

def chi (d L : ℕ) (J β : ℝ) := moment d L J β / volume d L

theorem volume_card (d L : ℕ) : volume d L = Fintype.card (TorusSite d L) := by
  rw [torusSite_card]
  rfl

include hl

theorem volume_pos (d : ℕ) : 0 < volume d L := by
  have h : 0 < L := by omega
  unfold volume
  positivity

theorem moment_pos (d : ℕ) : 0 < moment d L J β := by
  let z : Spin (TorusSite d L) := fun _ => true
  have hz : magnet z = volume d L := by simp [magnet,z,spinSign,volume_card]
  refine Finset.sum_pos' (fun x _ => mul_nonneg (gibbsProb_pos _ _ _ _).le (sq_nonneg _))
    ⟨z,Finset.mem_univ _,?_⟩
  rw [hz]
  exact mul_pos (gibbsProb_pos _ _ _ _) (pow_pos (volume_pos hl d) _)

theorem chi_pos (d : ℕ) : 0 < chi d L J β :=
  div_pos (moment_pos hl J β d) (volume_pos hl d)

omit hl

def tilt (i : TorusSite d L) (x : Spin (TorusSite d L)) :=
  2 * isingRate β (torusLoss J 0 i x) - 1

def slack (d L : ℕ) (J β : ℝ) :=
  ∑ i : TorusSite d L, ∑ x, gibbsProb J 0 β x * (tilt J β i x)^2

theorem slack_nonneg (d L : ℕ) : 0 ≤ slack d L J β :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (gibbsProb_pos _ _ _ _).le (sq_nonneg _)

include hl

theorem edge_tilt (i : TorusSite d L) :
    ∑ x, edge J β i x * tilt J β i x = 0 := by
  have h := Equiv.sum_comp (fullFlip i) (fun x => edge J β i x * tilt J β i x)
  have ht (x : Spin (TorusSite d L)) :
      tilt J β i (fullFlip i x) = -tilt J β i x := by
    have ha : torusLoss J 0 i (fullFlip i x) = -torusLoss J 0 i x := by
      rw [torusLoss_eq_energy_diff hl,torusLoss_eq_energy_diff hl,fullFlip_involutive]
      ring
    rw [tilt,tilt,ha,isingRate_neg]
    ring
  simp only [ht,edge_flip hl,mul_neg,Finset.sum_neg_distrib] at h
  linarith

theorem energy_magnet (d : ℕ) :
    energy J β (magnet (d := d) (L := L)) + slack d L J β = volume d L := by
  rw [energy,slack,← Finset.sum_add_distrib,volume_card]
  suffices ∀ i : TorusSite d L,
      (∑ x, edge J β i x * (magnet (fullFlip i x) - magnet x)^2 / 2) +
      (∑ x, gibbsProb J 0 β x * (tilt J β i x)^2) = 1 by
    simp only [this, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  intro i
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ x, (gibbsProb J 0 β x + 2 * (edge J β i x * tilt J β i x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [jump,edge,tilt]
      ring
    _ = 1 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,edge_tilt hl,gibbsProb_sum]; ring

theorem adjusted_bound (d : ℕ) :
    mswSpectralGap d L (β*J) * chi d L J β + slack d L J β / volume d L ≤ 1 := by
  rw [chi,← mul_div_assoc,← add_div,div_le_iff₀ (volume_pos hl d),one_mul]
  refine le_trans ?_ (energy_magnet hl J β d).le
  refine add_le_add ?_ le_rfl
  exact poincare hl J β magnet (magnet_mean J β d L)

theorem product_bound (d : ℕ) :
    mswSpectralGap d L (β*J) * chi d L J β ≤ 1 :=
  (le_add_of_nonneg_right
    (div_nonneg (slack_nonneg J β d L) (volume_pos hl d).le)).trans (adjusted_bound hl J β d)

theorem gap_bound (d : ℕ) :
    mswSpectralGap d L (β*J) ≤ (chi d L J β)⁻¹ := by
  rw [← one_div,le_div_iff₀ (chi_pos hl J β d)]
  exact product_bound hl J β d

end Susc
end
end IsingStability.Stopped


