import RecheckSpectator

/-! # Pure unamplified witnesses on tori with an untouched coordinate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

variable {d L : ℕ} (J h : ℝ) (i j : TorusSite d L)

theorem torus_has_space (hd : 1 ≤ d) (hl : 3 ≤ L) (hx : d ≠ 1 ∨ L ≠ 3) :
    2*d+1 < L^d := by
  by_cases h : d = 1
  · subst d
    rw [pow_one]
    omega
  have h3 (n : ℕ) : 2*(n+2)+1 < 3^(n+2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n+1+2 = n+2+1 by omega,pow_succ]
      omega
  have he : 2*(d-2+2)+1 < 3^(d-2+2) := h3 (d-2)
  rw [Nat.sub_add_cancel (show 2 ≤ d by omega)] at he
  exact he.trans_le (Nat.pow_le_pow_left hl d)

theorem zeroBath_no_extra (hd : 1 ≤ d) (hl : 3 ≤ L) (hx : d ≠ 1 ∨ L ≠ 3 ∨ J = 0) :
    zeroBathPlain J h i := by
  by_cases hx' : d ≠ 1 ∨ L ≠ 3
  · exact zeroBath_plain_of_card J h i hl (torus_has_space hd hl hx')
  have hj : J = 0 := by tauto
  have hc : ({i} : Finset (TorusSite d L)).card < (closedNbr i).card := by
    rw [Finset.card_singleton,closedNbr_card hl]
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  rw [Finset.mem_singleton] at hk
  exact zeroBath_spectator J h i k hk (Or.inl hj)

theorem zeroBath_torus_trace_exact (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 < J)
    (hx : d ≠ 1 ∨ L ≠ 3) (t : ℝ) (ht : 0 ≤ t) :
    let a := Real.exp (-t/2)
    traceSize (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i) =
      2*a-(2*a-a^2)/(↑(2*(2*d+1)):ℝ) := by
  have hu := zeroBath_plain_of_card J h i hl (torus_has_space hd hl hx)
  exact (zeroBath_plain_trace J h i hu t ht).trans (zeroBath_diamond_torus J h i hl hJ t ht)

end
end IsingStability.Stopped
