import Cut27Test
import Plus27Periodic

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d : ℕ} {K : ℝ}

/-- Each directed exit contributes once, even if several exits meet one outside site. -/
def phi (S : Finset (PhaseSite d)) (K : ℝ) :=
  Real.tanh K * ∑ z ∈ S, ∑ k : Fin d × Bool, if phaseMove z k ∈ S then 0 else finiteCorr K S 0 z

theorem phi_nonneg (hK : 0 ≤ K) (S : Finset (PhaseSite d)) : 0 ≤ phi S K :=
  mul_nonneg (tanh_bounds hK).1 (Finset.sum_nonneg fun z _ =>
    Finset.sum_nonneg fun _ _ => by split; exact le_rfl; exact finiteCorr_nonneg hK _ _ _)

end
end IsingStability.Stopped.Susc.Free.SL
