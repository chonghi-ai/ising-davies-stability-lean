import Necessity50

/-! Extraction tests for the physical critical inverse temperature. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open IsingStability.Stopped.Susc.Free.SL

variable {d : ℕ} {κ : ℝ} {F : Set Model} (hd : 0 < d) (hk : 0 ≤ κ)

include hd hk in
example : ZeroNecessary d κ (criticalBeta d 1) :=
  zero_necessary_actual hd hk

include hd hk in
example (h : Relax d F) : Region d (criticalBeta d 1) F :=
  necessary_family hd hk (.inl h)

include hd hk in
example (h : Rapid d κ F) : Region d (criticalBeta d 1) F :=
  necessary_family hd hk (.inr h)

include hd hk in
example (h : Relax d F ∨ Rapid d κ F) :
    (∀ x : ℝ, (x,(0:ℝ)) ∈ closure (imageKH F) → ENNReal.ofReal x < criticalBeta d 1) ∧
    (∃ M : ℝ, ∀ m ∈ F, 2 * (d:ℝ) * (m.β*m.J) - m.β * |m.h| ≤ M) :=
  necessary_family hd hk h

include hd in
example (h : Relax d F ∨ Rapid d 0 F) :
    Region d (criticalBeta d 1) F :=
  necessary_family hd le_rfl h

include hd hk in
example (h : Relax d F ∨ Rapid d κ F) (x : ℝ) (he : ENNReal.ofReal x = criticalBeta d 1) :
    (x, (0:ℝ)) ∉ closure (imageKH F) :=
  exclude_critical_limit hd hk h he.ge

include hd hk in
example (h : Relax d F ∨ Rapid d κ F) (x : ℝ) (he : criticalBeta d 1 < ENNReal.ofReal x) :
    (x, (0:ℝ)) ∉ closure (imageKH F) :=
  exclude_critical_limit hd hk h he.le

include hd in
example : 0 < criticalBeta d 1 :=
  Susc.Free.SL.critical_pos hd zero_le_one

example : criticalBeta 1 1 = ⊤ :=
  Susc.Free.SL.critical_chain zero_le_one

example (x : ℝ) : ENNReal.ofReal x < criticalBeta 1 1 := by
  rw [Susc.Free.SL.critical_chain (J := 1) zero_le_one]
  exact ENNReal.ofReal_lt_top

example : Region 1 (criticalBeta 1 1) F ↔ Bounded 1 F :=
  line_region_iff_bounded F

example (h : Relax 1 F ∨ Rapid 1 0 F) : Bounded 1 F :=
  (line_region_iff_bounded F).mp (necessary_family (by decide) le_rfl h)

end
end IsingStability.Stopped.Family48
