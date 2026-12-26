import Wing30Criterion
import Wing30Floor
import Wing30Log

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} {J h β : ℝ} (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hc : Compare d L J h β) (I : Finset (TorusSite d L)) (τ z : Spin (TorusSite d L))

include hl hJ hb hc
theorem conditional_log {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) :
    |Real.log (two (pin J h β I τ) z i j) -
      Real.log (one (pin J h β I τ) z i * one (pin J h β I τ) z j)| ≤
        Susc.corr J β i j / (4 * rateFloor d J h β ^ 2) := by
  have h₀ := (rateFloor_pos d J h β).le
  have hx := one_floor J h β I τ z hl hJ hb hi
  have hy := one_floor J h β I τ z hl hJ hb hj
  have he := mul_le_mul hx hy h₀ (h₀.trans hx)
  rw [← pow_two] at he
  exact (log_comparison (pow_pos (rateFloor_pos _ _ _ _) 2)
    (two_floor J h β I τ z hl hJ hb hi hj hn) he (pair_cost hc I τ z hi hj hn)).trans_eq
      (by ring)

theorem second_log {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j)
    {A : Finset (TorusSite d L)} (ha : A ⊆ I) (h₁ : i ∉ A) (h₂ : j ∉ A) :
    let f := fun B => Real.log (prob (pin J h β I τ) z B)
    |f (insert i (insert j A)) - f (insert j A) - (f (insert i A) - f A)| ≤
      Susc.corr J β i j / (4 * rateFloor d J h β ^ 2) := by
  let p := pin J h β I τ
  let s := fill A τ (view A z)
  let q := pin J h β (I \ A) s
  have he : after p z A = q := pin_cond J h β I A τ ha _
  have h₀ : 0 < prob p z A := mass_positive J h β I A τ ha _
  have hi' := Finset.mem_sdiff.mpr ⟨hi,h₁⟩
  have hj' := Finset.mem_sdiff.mpr ⟨hj,h₂⟩
  have hu := rateFloor_pos d J h β
  have hx : 0 < one q z i := hu.trans_le (one_floor J h β _ s z hl hJ hb hi')
  have hy : 0 < one q z j := hu.trans_le (one_floor J h β _ s z hl hJ hb hj')
  have ht : 0 < two q z i j := (pow_pos hu 2).trans_le (two_floor J h β _ s z hl hJ hb hi' hj' hn)
  have hk := conditional_log hl hJ hb hc _ s z hi' hj' hn
  have hp : ∀ x, 0 ≤ p x := pin_nn _ _ _ _ _
  dsimp only
  rw [prob_double p z A i j hp,prob_insert p z A j hp,prob_insert p z A i hp,he,
    Real.log_mul h₀.ne' ht.ne',Real.log_mul h₀.ne' hy.ne',Real.log_mul h₀.ne' hx.ne']
  rw [Real.log_mul hx.ne' hy.ne'] at hk
  refine le_trans (le_of_eq (congrArg abs ?_)) hk
  change Real.log (prob p z A) + Real.log (two q z i j) -
    (Real.log (prob p z A) + Real.log (one q z j)) -
    (Real.log (prob p z A) + Real.log (one q z i) - Real.log (prob p z A)) =
    Real.log (two q z i j) - (Real.log (one q z i) + Real.log (one q z j))
  ring

end
end IsingStability.Stopped.Wing
