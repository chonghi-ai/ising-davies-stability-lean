import ChartOsc

/-!
# Pauli conjugations on the full configuration algebra

The two Boolean values index X and Z, respectively. All the maps
commute as conjugations, including the two maps at a single site.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def spinPauli (i : V) (z : Bool) : Block (Spin V) :=
  if z then pauliZ (fun σ : Spin V => σ i) else pauliX (fullFlip i)

def spinAd (i : V) (z : Bool) : EndBlock (Spin V) where
  toFun O := spinPauli i z * O * spinPauli i z
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem spinAd_X_apply (i : V) (O : Block (Spin V)) (σ τ : Spin V) :
    spinAd i false O σ τ = O (fullFlip i σ) (fullFlip i τ) := by
  change (pauliX (fullFlip i) * O * pauliX (fullFlip i)) σ τ = _
  rw [pauliX, rowFlip_sandwich _ (fullFlip_involutive _), one_mul, mul_one]

theorem spinAd_Z_apply (i : V) (O : Block (Spin V)) (σ τ : Spin V) :
    spinAd i true O σ τ = if σ i = τ i then O σ τ else -O σ τ := by
  change (pauliZ (fun σ : Spin V => σ i) * O * pauliZ (fun σ : Spin V => σ i)) σ τ = _
  rw [pauliZ, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases σ i <;> cases τ i <;> simp

theorem spinAd_involutive (i : V) (z : Bool) (O : Block (Spin V)) :
    spinAd i z (spinAd i z O) = O := by
  ext σ τ
  cases z
  · rw [spinAd_X_apply, spinAd_X_apply, fullFlip_involutive, fullFlip_involutive]
  · rw [spinAd_Z_apply, spinAd_Z_apply]
    split <;> simp

theorem spinAd_norm (i : V) (z : Bool) (O : Block (Spin V)) :
    ‖spinAd i z O‖ = ‖O‖ := by
  cases z
  · have h : spinAd i false O = relabelBlock (fullFlip i).symm O := by
      ext σ τ
      rw [spinAd_X_apply, relabelBlock_apply]
      rfl
    rw [h, relabelBlock_norm]
  · let D := pauliZ (fun σ : Spin V => σ i)
    have hd : ‖D‖ ≤ 1 := by
      unfold D
      rw [pauliZ, Matrix.l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ => ?_
      cases σ i <;> simp
    have hn (M : Block (Spin V)) : ‖spinAd i true M‖ ≤ ‖M‖ := by
      change ‖D * M * D‖ ≤ _
      calc
        _ ≤ ‖D * M‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖D * M‖ := mul_le_of_le_one_right (norm_nonneg _) hd
        _ ≤ ‖D‖ * ‖M‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖M‖ := mul_le_of_le_one_left (norm_nonneg _) hd
    refine le_antisymm (hn O) ?_
    have h := hn (spinAd i true O)
    rwa [spinAd_involutive] at h

theorem spinAd_osc (i : V) (z : Bool) (O : Block (Spin V)) :
    ‖spinAd i z O - O‖ = if z then fullZ i O else fullX i O := by
  cases z <;> rfl

theorem fullQ_spinAd (i : V) (O : Block (Spin V)) :
    fullQ i O = ‖spinAd i false O - O‖ + ‖spinAd i true O - O‖ := rfl

theorem fullQ_upper (i : V) (O : Block (Spin V)) : fullQ i O ≤ 4 * ‖O‖ := by
  rw [fullQ_spinAd]
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  rw [spinAd_norm, spinAd_norm]
  linarith

end
end IsingStability.Stopped
