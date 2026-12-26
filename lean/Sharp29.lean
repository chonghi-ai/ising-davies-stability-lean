import Sharp29Derivative
import Sharp29Finish

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable {d : ℕ} {J β β' : ℝ}

theorem ordered_from_sep (hJ : 0 < J) (hb : 0 ≤ β) (hb' : β ≤ β')
    (hs : ∀ (N : ℕ) (i : ↥(cube d N)), i.val = 0 → sep p0 q0 (β*J) (H d N) (some i) none) :
    1 - Real.exp (β*J - β'*J) ≤ slabMStar d J β' :=
  ordered_lower hJ hb hb' hs (fun N i _ => derivative_sep p0 q0 (H d N) (some i) none)

theorem sharp (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J) :
    ∃ (N : ℕ) (i : ↥(cube d N)) (S : Finset (Vertex d N)), i.val = 0 ∧ some i ∈ S ∧
      none ∉ S ∧ cost p0 q0 (β*J) (H d N) (some i) S < 1 :=
  from_derivative hJ hb he (fun N i _ => derivative_sep p0 q0 (H d N) (some i) none)

end
end IsingStability.Stopped.Susc.Free.SL.FK
