import Peierls28Order

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {d : ℕ} {J : ℝ}

theorem zero_coupling (hd : 0 < d) : criticalBeta d 0 = ⊤ := by
  apply criticalBeta_top.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hu : slabMStar d 0 b = slabMStar d 0 0 := by
    unfold slabMStar
    apply iInf_congr
    intro m
    let i : ↥(cube d m) := ⟨0,zero_in _ _⟩
    rw [← ghost_centre 0 b i rfl,← ghost_centre 0 0 i rfl,mul_zero,mul_zero]
  have h0 : (0:ℝ) ∈ orderedSet d 0 := ⟨le_rfl,hu ▸ hb.2⟩
  have he : criticalBeta d 0 ≤ ENNReal.ofReal 0 := sInf_le (Set.mem_image_of_mem _ h0)
  rw [ENNReal.ofReal_zero] at he
  exact (critical_pos hd le_rfl).not_ge he

theorem finite_iff (hd : 0 < d) (hJ : 0 ≤ J) :
    criticalBeta d J ≠ ⊤ ↔ 2 ≤ d ∧ 0 < J := by
  constructor
  · intro hc
    constructor
    · by_contra! hn
      have he : d = 1 := by omega
      subst d
      exact hc (critical_chain hJ)
    · exact lt_of_le_of_ne hJ fun he => hc (he ▸ zero_coupling hd)
  · exact fun h => finite h.1 h.2

theorem ordered_iff (hd : 0 < d) (hJ : 0 ≤ J) :
    (orderedSet d J).Nonempty ↔ 2 ≤ d ∧ 0 < J := by
  rw [← Set.ne_empty_iff_nonempty, ← finite_iff hd hJ]
  exact not_congr criticalBeta_top.symm

theorem real_bounds (hd : 2 ≤ d) (hJ : 0 < J) :
    0 < (criticalBeta d J).toReal ∧ (criticalBeta d J).toReal ≤ Real.log 8 / (2*J) := by
  have hf := finite hd hJ
  refine ⟨ENNReal.toReal_pos (critical_pos (by omega : 0 < d) hJ.le).ne' hf,?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le hf (div_nonneg (Real.log_nonneg (by norm_num))
    (by positivity))).mp (upper_bound hd hJ)

theorem nonsummable (hd : 2 ≤ d) (hJ : 0 < J) :
    ¬Summable (G (d := d) ((criticalBeta d J).toReal * J)) :=
  critical_nonsummable hJ.le (real_critical hd hJ)

end Susc.Free.Pei
end
end IsingStability.Stopped
