import PauliTwirl

/-!
# Normalized partial trace and the fixed algebra

At a pair of spectator configurations, average the diagonal entries
in the support register. The result occupies the entire diagonal of
that sector with zero off-diagonal entries.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]

def sectorMean (O : Block (Spin V)) (s t : Spin {i // ¬ P i}) : ℂ :=
  (Fintype.card (Spin {i // P i}) : ℂ)⁻¹ *
    matrixTrace _ (exteriorSector s t (relabelBlock (supportSplit P) O))

def pauliAverage (O : Block (Spin V)) : Block (Spin V) :=
  Matrix.of fun σ τ => if (supportSplit P σ).2 = (supportSplit P τ).2
    then sectorMean P O (supportSplit P σ).1 (supportSplit P τ).1 else 0

theorem pauliAverage_sector (O : Block (Spin V)) (s t : Spin {i // ¬ P i}) :
    exteriorSector s t (relabelBlock (supportSplit P) (pauliAverage P O)) =
      sectorMean P O s t • (1 : Block (Spin {i // P i})) := by
  ext a b
  simp [exteriorSector_apply, relabelBlock_apply, pauliAverage, Matrix.one_apply]

theorem pauliAverage_off (O : Block (Spin V)) (σ τ : Spin V)
    (i : V) (hi : P i) (hne : σ i ≠ τ i) : pauliAverage P O σ τ = 0 := by
  have hd : (supportSplit P σ).2 ≠ (supportSplit P τ).2 :=
    fun h => hne (congrFun h ⟨i,hi⟩)
  simp [pauliAverage, hd]

theorem sectorMean_half_add (O M : Block (Spin V)) (s t : Spin {i // ¬ P i}) :
    sectorMean P ((1/2:ℝ) • (O + M)) s t =
      (1/2:ℝ) • (sectorMean P O s t + sectorMean P M s t) := by
  unfold sectorMean
  rw [map_smul, map_add, map_smul, map_add, map_smul, map_add, mul_smul_comm, mul_add]


omit [Fintype V] in
theorem split_flip_inside (i : V) (hi : P i) (σ : Spin V) :
    supportSplit P (fullFlip i σ) =
      ((supportSplit P σ).1, fullFlip (⟨i,hi⟩ : {i // P i}) (supportSplit P σ).2) := by
  apply Prod.ext
  · funext j
    have hn : j.val ≠ i := fun h => j.property (h.symm ▸ hi)
    simp [supportSplit_apply, fullFlip, hn]
  · funext j
    simp only [supportSplit_apply, fullFlip, Equiv.coe_fn_mk, Function.update_apply]
    simp only [Subtype.ext_iff]

omit [Fintype V] in
theorem split_flip_inside_symm (i : V) (hi : P i)
    (s : Spin {j // ¬ P j}) (a : Spin {j // P j}) :
    fullFlip i ((supportSplit P).symm (s,a)) =
      (supportSplit P).symm (s,fullFlip (⟨i,hi⟩ : {i // P i}) a) := by
  apply (supportSplit P).injective
  rw [split_flip_inside P i hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem sectorMean_spinAd (i : V) (hi : P i) (z : Bool)
    (O : Block (Spin V)) (s t : Spin {j // ¬ P j}) :
    sectorMean P (spinAd i z O) s t = sectorMean P O s t := by
  unfold sectorMean
  congr 1
  rw [matrixTrace_apply, matrixTrace_apply]
  cases z
  · refine Fintype.sum_equiv (fullFlip (⟨i,hi⟩ : {i // P i})) _ _ fun a => ?_
    simp only [exteriorSector_apply, relabelBlock_apply, spinAd_X_apply,
      split_flip_inside_symm P i hi]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [exteriorSector_apply, exteriorSector_apply, relabelBlock_apply, relabelBlock_apply,
      spinAd_Z_apply, ite_eq_left]
    change (supportSplit P ((supportSplit P).symm (s,a))).2 ⟨i,hi⟩ =
      (supportSplit P ((supportSplit P).symm (t,a))).2 ⟨i,hi⟩
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem sectorMean_spinHalf (i : V) (hi : P i) (z : Bool)
    (O : Block (Spin V)) (s t : Spin {j // ¬ P j}) :
    sectorMean P (spinHalf i z O) s t = sectorMean P O s t := by
  rw [spinHalf_apply, sectorMean_half_add, sectorMean_spinAd P i hi]
  module

end
end IsingStability.Stopped
