import Wing30Base
import Wing30Transfer

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

open Susc.Free.SL

variable {d L a : ℕ} {J h β : ℝ}

theorem uniform_from_scale (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (ha : 0 < a) (he : ∀ L, 3 ≤ L → ∀ i j : TorusSite d L, ∀ n : ℕ,
      n*a ≤ torusDepth i j → Susc.corr J β i j ≤ (1/2)^n) (h : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L),
      ∀ τ, FrozenLSI J h β I τ γ := by
  have hp := rateFloor_pos d J h β
  obtain ⟨C,hC,hu⟩ := Geo.uniform hd hp ha _ (base_pos hp)
  refine ⟨C⁻¹,inv_pos.mpr hC,fun L hl I τ => transfer J h β I τ hC ?_⟩
  exact hu L hl _ (test_nn J h β) (terminal hl hJ hb) (step hl hJ hb h (he L hl)) I

theorem frozen_LSI (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) (h : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L),
      ∀ τ, FrozenLSI J h β I τ γ := by
  obtain ⟨a,ha,ht⟩ := scale hJ hb he
  exact uniform_from_scale hd hJ.le hb ha ht h

end
end IsingStability.Stopped.Wing
