import Sharp29Integrate

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL.FK

variable {d : ℕ} {J β β' : ℝ}

theorem ordered_lower (hJ : 0 < J) (hb : 0 ≤ β) (hb' : β ≤ β')
    (hs : ∀ (N : ℕ) (i : ↥(cube d N)), i.val = 0 → sep p0 q0 (β*J) (H d N) (some i) none)
    (hder : ∀ (N : ℕ) (i : ↥(cube d N)) (K : ℝ), 0 ≤ K → sep p0 q0 K (H d N) (some i) none →
      ∃ r, HasDerivAt (fun t => corr p0 q0 t (H d N) (some i) none) r K ∧
        1 - corr p0 q0 K (H d N) (some i) none ≤ r) :
    1 - Real.exp (β*J-β'*J) ≤ slabMStar d J β' := by
  apply le_ciInf
  intro N
  let i : ↥(cube d N) := ⟨0,zero_in _ _⟩
  have he := integrated_sep p0 q0 (mul_nonneg hb hJ.le)
    (mul_le_mul_of_nonneg_right hb' hJ.le) (hs N i rfl) (hder N i)
  rw [ghost_centre J β' i rfl,ghost_centre J β i rfl] at he
  linarith only [he,mul_nonneg (boxPlus_nonneg hJ.le hb d N) (Real.exp_pos (β*J-β'*J)).le]

theorem from_derivative (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J)
    (hder : ∀ (N : ℕ) (i : ↥(cube d N)) (K : ℝ), 0 ≤ K → sep p0 q0 K (H d N) (some i) none →
      ∃ r, HasDerivAt (fun t => corr p0 q0 t (H d N) (some i) none) r K ∧
        1 - corr p0 q0 K (H d N) (some i) none ≤ r) :
    ∃ (N : ℕ) (i : ↥(cube d N)) (S : Finset (Vertex d N)), i.val = 0 ∧ some i ∈ S ∧
      none ∉ S ∧ cost p0 q0 (β*J) (H d N) (some i) S < 1 := by
  by_contra! h
  have hs (N : ℕ) (i : ↥(cube d N)) (hi : i.val = 0) :
      sep p0 q0 (β*J) (H d N) (some i) none := fun S => h N i S hi
  obtain ⟨u,h₁,h₂⟩ := exists_between he
  have ht := ENNReal.ofReal_toReal (h₂.trans_le le_top).ne
  have hu : β < u.toReal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mp (by rwa [ht])
  have hm : 0 < slabMStar d J u.toReal := by
    apply lt_of_lt_of_le _ (ordered_lower hJ hb hu.le hs hder)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr (mul_lt_mul_of_pos_right hu hJ)))
  have hm' : u.toReal ∈ orderedSet d J := ⟨ENNReal.toReal_nonneg,hm⟩
  exact h₂.not_ge (ht ▸ (show criticalBeta d J ≤ ENNReal.ofReal u.toReal from
    sInf_le (Set.mem_image_of_mem _ hm')))

end Susc.Free.SL.FK

end
end IsingStability.Stopped
