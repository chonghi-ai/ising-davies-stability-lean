import Polar49
import Cut27Necessity

/-!
# Uniform stability over parameter families, necessity

The critical inverse temperature is the extended infimum for J = 1.
At zero field the nonzero-field alternative is impossible. The fixed
model result applies at every finite limit supplied by Uniform48.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open IsingStability.Stopped.Susc.Free.SL

variable {d : ℕ} {κ : ℝ} {F : Set Model}

/-- Instantiate the zero-field necessity input at the actual critical point. -/
theorem zero_necessary_actual (hd : 0 < d) (hk : 0 ≤ κ) :
    ZeroNecessary d κ (criticalBeta d 1) := by
  intro x hx hs
  have hh := Susc.Free.SL.necessary_stable (J := 1) (h := 0) (β := x)
    hd zero_le_one hx hk hs
  exact hh.resolve_right (fun hn => hn rfl)

/-- Theorem 1.2, (B) or (C) implies both conditions of (A). -/
theorem necessary_family (hd : 0 < d) (hk : 0 ≤ κ)
    (h : Relax d F ∨ Rapid d κ F) : Region d (criticalBeta d 1) F :=
  ⟨avoids_of_zero hd hk (zero_necessary_actual hd hk) h,
   bounded_of_relax_or_rapid hd hk h⟩

/-- This includes equality at any finite critical point. -/
theorem exclude_critical_limit (hd : 0 < d) (hk : 0 ≤ κ)
    (h : Relax d F ∨ Rapid d κ F) {x : ℝ}
    (hx : criticalBeta d 1 ≤ ENNReal.ofReal x) :
    (x, (0 : ℝ)) ∉ closure (imageKH F) :=
  fun hm => ((necessary_family hd hk h).1 x hm).not_ge hx

/-- In dimension one every finite K lies strictly below the critical value. -/
theorem line_region_iff_bounded (F : Set Model) :
    Region 1 (criticalBeta 1 1) F ↔ Bounded 1 F := by
  rw [Susc.Free.SL.critical_chain (J := 1) zero_le_one]
  exact region_top_iff

end
end IsingStability.Stopped.Family48
