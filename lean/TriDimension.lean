import TriAncilla

/-! # Exact minimal ancilla dimension on every positive-dimensional torus -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open WithLp
namespace Triangle


variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)

def minDim (d L : ℕ) (J : ℝ) := if d = 1 ∧ L = 3 ∧ J ≠ 0 then 2 else 1

theorem diamond_pos (t : ℝ) (ht : 0 ≤ t) : 0 < diamondSize (errorMap J h i t) := by
  rw [errorMap,zeroBath_diamond_exact J h i t ht]
  let r := Real.exp (-t/2)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let m := (zeroBathLabels J h i).card
  have hm : (m:ℝ)⁻¹ ≤ 1 := zeroBath_recip _ (zeroBathLabels_pos J h i)
  have hn : 0 ≤ 2*r-r^2 := by nlinarith
  change 0 < 2*r-(2*r-r^2)/(m:ℝ)
  rw [div_eq_mul_inv]
  linarith only [sq_pos_of_pos hr,mul_le_of_le_one_right hn hm]

variable (A : Type) [Fintype A] [DecidableEq A]

def Attains (t : ℝ) : Prop :=
  ∃ M : Block (A × Spin (TorusSite d L)), traceNorm M ≤ 1 ∧
    traceNorm (amp A (errorMap J h i t) M) = diamondSize (errorMap J h i t)

def PureForAll : Prop :=
  ∃ ρ : Block (A × Spin (TorusSite d L)), IsState ρ ∧ ρ * ρ = ρ ∧
    ∀ t : ℝ, 0 ≤ t → traceNorm (amp A (errorMap J h i t) ρ) = diamondSize (errorMap J h i t)

theorem pure_attains (hp : PureForAll J h i A) (t : ℝ) (ht : 0 ≤ t) :
    Attains J h i A t := by
  obtain ⟨ρ,hs,_,he⟩ := hp
  exact ⟨ρ,(traceNorm_state _ hs).le,he t ht⟩

theorem one_tag (ha : Fintype.card A = 1) (hp : zeroBathPlain J h i) :
    PureForAll J h i A := by
  obtain ⟨a,_⟩ := Fintype.card_eq_one_iff.mp ha
  let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp ha.le
  let e := dropTag A (Spin (TorusSite d L)) a
  obtain ⟨ρ,hs,hρ,he⟩ := hp
  refine ⟨relabelBlock e.symm ρ,isState_relabel _ _ hs,?_,fun t ht => ?_⟩
  · rw [← relabelBlock_mul,hρ]
  have hu : errorMap J h i t (relabelBlock e (relabelBlock e.symm ρ)) =
      relabelBlock e (amp A (errorMap J h i t) (relabelBlock e.symm ρ)) := by
    ext x y
    rfl
  rw [← traceNorm_relabel e,← hu]
  exact (he t ht).1

theorem dim_lower (t : ℝ) (ht : 0 ≤ t) (hw : Attains J h i A t) :
    minDim d L J ≤ Fintype.card A := by
  obtain ⟨M,hM,he⟩ := hw
  rw [minDim]
  split
  · rename_i hx
    obtain ⟨rfl,rfl,hJ⟩ := hx
    by_contra! hc
    obtain ⟨C,h0,hc',hb⟩ := too_small J h A i hJ (by omega) t ht
    exact hc'.not_ge (he.symm.trans_le ((hb M).trans (mul_le_of_le_one_right h0 hM)))
  cases isEmpty_or_nonempty A with
  | inl hi =>
    have hz : amp A (errorMap J h i t) M = 0 := by ext x; exact isEmptyElim x.1
    rw [hz,traceNorm_zero] at he
    exact ((diamond_pos J h i t ht).ne he).elim
  | inr hn => exact Fintype.card_pos

variable (hd : 1 ≤ d) (hl : 3 ≤ L)
include hd hl

theorem dim_upper (hm : minDim d L J ≤ Fintype.card A) :
    PureForAll J h i A := by
  by_cases ha : 2 ≤ Fintype.card A
  · exact two_tags J h i A ha
  rw [minDim] at hm
  split at hm
  · contradiction
  rename_i hx
  apply one_tag J h i A (by omega)
  apply zeroBath_no_extra J h i hd hl
  tauto

theorem attains_iff (t : ℝ) (ht : 0 ≤ t) :
    Attains J h i A t ↔ minDim d L J ≤ Fintype.card A :=
  ⟨dim_lower J h i A t ht,fun hm => pure_attains J h i A (dim_upper J h i A hd hl hm) t ht⟩

theorem pure_iff :
    PureForAll J h i A ↔ minDim d L J ≤ Fintype.card A :=
  ⟨fun hp => dim_lower J h i A 0 le_rfl (pure_attains J h i A hp 0 le_rfl),
    dim_upper J h i A hd hl⟩

theorem least_dim (t : ℝ) (ht : 0 ≤ t) :
    IsLeast {n : ℕ | Attains J h i (Fin n) t} (minDim d L J) := by
  refine ⟨(attains_iff J h i (Fin (minDim d L J)) hd hl t ht).mpr (by simp),?_⟩
  intro n hn
  simpa using dim_lower J h i (Fin n) t ht hn

end Triangle
end
end IsingStability.Stopped
