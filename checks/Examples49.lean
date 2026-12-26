import Polar49

/-! Public interface checks. Only the physical assumptions are supplied. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

variable {d L : ℕ} {κ : ℝ} (hd : 0 < d) (hk : 0 ≤ κ) (hL : 3 ≤ L)
variable (m : Model) (F : Set Model)

example (d : ℕ) (F : Set Model) : PolarBound d F := polar_bound d F

include hd hk in
example (h : Relax d F ∨ Rapid d κ F) :
    ∃ M : ℝ, ∀ x ∈ F, 2 * (d:ℝ) * (x.β * x.J) - x.β * |x.h| ≤ M :=
  bounded_of_relax_or_rapid hd hk h

include hd in
example (h : Relax d F) : Bounded d F :=
  bounded_of_relax_or_rapid (κ := 0) hd le_rfl (.inl h)

include hd hk in
example (h : Rapid d κ F) : Bounded d F :=
  bounded_of_relax_or_rapid hd hk (.inr h)

include hL in
example : 2 * Real.exp (-(((L^d : ℕ) : ℝ) * 0 / (1 + Real.exp (2 * deficit d m)))) - 1 =
    uTorus d L hL m.J m.h m.β 0 := by
  rw [uTorus_zero]
  norm_num

include hL in
example (t : ℝ) (ht : 0 ≤ t) :
    2 * Real.exp (-(((L^d : ℕ) : ℝ) * t / (1 + Real.exp (2 * deficit d m)))) - 1 ≤
      uTorus d L hL m.J m.h m.β t :=
  polar_exp hL m t ht

example (J h : ℝ) (hj : 0 < J) (i : TorusSite d 3) (b : Bool) :
    (if b then 1 - torusProb J h 0 i (fun _ => b) else torusProb J h 0 i (fun _ => b)) ≤ 1/2 := by
  have hq := polar_rate le_rfl ⟨J,h,0,hj,le_rfl⟩ b i
  norm_num [deficit,K,H] at hq
  exact hq

example (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (J β : ℝ) (hj : 0 < J) (hb : 0 ≤ β) :
    2 * Real.exp (-((((3:ℕ)^d : ℕ) : ℝ) * t / (1 + Real.exp (2 * (2 * (d:ℝ) * (β*J)))))) - 1 ≤
      uTorus d 3 le_rfl J 0 β t := by
  simpa only [deficit,K,H,abs_zero,mul_zero,sub_zero] using
    polar_exp (d := d) le_rfl ⟨J,0,β,hj,hb⟩ t ht

example (d : ℕ) (J β : ℝ) (hj : 0 < J) (hb : 0 ≤ β) (i : TorusSite d 3) :
    torusProb J (2 * (d:ℝ) * J) β i (fun _ => false) ≤ 1/2 := by
  have hr := polar_rate le_rfl ⟨J,2 * (d:ℝ) * J,β,hj,hb⟩ false i
  rw [show deficit d ⟨J,2 * (d:ℝ) * J,β,hj,hb⟩ = 0 by
    simp only [deficit,K,H,abs_of_nonneg (show 0 ≤ 2 * (d:ℝ) * J by positivity)]
    ring] at hr
  norm_num at hr
  exact hr

example (d : ℕ) (J β : ℝ) (hj : 0 < J) (hb : 0 ≤ β) (i : TorusSite d 3) :
    1 - torusProb J (-(2 * (d:ℝ) * J)) β i (fun _ => true) ≤ 1/2 := by
  have hr := polar_rate le_rfl ⟨J,-(2 * (d:ℝ) * J),β,hj,hb⟩ true i
  rw [show deficit d ⟨J,-(2 * (d:ℝ) * J),β,hj,hb⟩ = 0 by
    simp only [deficit,K,H,abs_neg,abs_of_nonneg (show 0 ≤ 2 * (d:ℝ) * J by positivity)]
    ring] at hr
  norm_num at hr
  linarith only [hr]

include hk in
example (d : ℕ) :
    Real.log (4/3) / ((3:ℝ)^d) * (1 + Real.exp (2 * (2 * (d:ℝ) * (m.β*m.J) - m.β * |m.h|))) ≤
      gibbsHalfTime d m.J m.h m.β κ 3 :=
  escape_three m hk

example (d : ℕ) :
    Real.log (4/3) / ((3:ℝ)^d) * (1 + Real.exp (2 * deficit d m)) ≤
      gibbsHalfTime d m.J m.h m.β 0 3 :=
  escape_three m le_rfl

include hd hk in
example {kc : ENNReal} (hc : ZeroNecessary d κ kc) (h : Relax d F ∨ Rapid d κ F) :
    Region d kc F :=
  ⟨avoids_of_zero hd hk hc h, bounded_of_relax_or_rapid hd hk h⟩

include hd hk in
example {kc : ENNReal} (hc : ZeroNecessary d κ kc) :
    Characterization d κ kc F ↔ (Region d kc F → Stable d κ F) :=
  reduce_two_inputs hd hk hc (polar_bound d F)

end
end IsingStability.Stopped.Family48
