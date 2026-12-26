import Sharp29Scale
import Rows29Sharp
import Cut27Rates

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable {d : ℕ} {J β c : ℝ}

theorem cut_threshold (hJ : 0 < J) (hb : 0 ≤ β) (hc : 0 < c) (hu : c ≤ 1) :
    AllCuts d (β*J) c ↔ criticalBeta d J ≤ ENNReal.ofReal β := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨N,i,S,hi,hs,hn,hc'⟩ := cheap hJ hb he hc
    exact hc'.not_ge (h N i hi S hs hn)
  intro he N i hi S hs hn
  by_contra! hx
  exact he.not_gt ((phase_shape hJ hb).mpr
    (ghost_to_phi (mul_nonneg hb hJ.le) hi hs hn (hx.trans_le hu)))

theorem critical_cuts (hJ : 0 < J) (hf : criticalBeta d J ≠ ⊤) :
    AllCuts d ((criticalBeta d J).toReal*J)
      (Real.tanh ((criticalBeta d J).toReal*J))⁻¹ := by
  have ht : 0 < Real.tanh ((criticalBeta d J).toReal*J) :=
    pos_of_mul_pos_right (Wcrit_bounds hJ.le hf).1 (by positivity : (0:ℝ) ≤ d)
  intro N i hi S hs hn
  rw [← one_div,div_le_iff₀ ht,mul_comm,← ghost_phi_eq hi hs hn]
  by_contra! hx
  have he := (phase_shape hJ ENNReal.toReal_nonneg).mpr
    (show Contracting d ((criticalBeta d J).toReal * J) from
      ⟨ghostShape S,hi ▸ ((ghostShape_mem S i).mpr hs),hx⟩)
  rw [ENNReal.ofReal_toReal hf] at he
  exact lt_irrefl _ he

theorem critical_exponential (hJ : 0 < J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    1 - Real.exp (((criticalBeta d J).toReal*J - β*J) /
      Real.tanh ((criticalBeta d J).toReal*J)) ≤ slabMStar d J β := by
  rw [div_eq_inv_mul]
  exact scaled_order hJ.le ENNReal.toReal_nonneg (excluded_glb hb he).2
    (critical_cuts hJ (he.trans_lt ENNReal.ofReal_lt_top).ne)

end
end IsingStability.Stopped.Susc.Free.SL.FK
