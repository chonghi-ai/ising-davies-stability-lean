import Wing30Step
import Cov30Uniform
import Geo30Explicit

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section
section

variable {d L : ℕ} {J h β : ℝ} (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ z : Spin (TorusSite d L))

include hl hJ hb
theorem strong_second {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) (hr : Susc.corr J β i j ≤ 1/2)
    {A : Finset (TorusSite d L)} (ha : A ⊆ I) (h₁ : i ∉ A) (h₂ : j ∉ A) :
    let f := fun B => Real.log (prob (pin J h β I τ) z B)
    |f (insert i (insert j A)) - f (insert j A) - (f (insert i A) - f A)| ≤
      8 * Susc.corr J β i j := by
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
  have hk := DSS.uniform_log (h := h) hl hJ hb _ s z hi' hj' hn hr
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
section

variable {d L : ℕ} {J h β : ℝ} (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {I X Y : Finset (TorusSite d L)} (τ : Spin (TorusSite d L))
    (hx : X ⊆ I) (hy : Y ⊆ I) (hd : Disjoint X Y) {t : ℝ}

include hl hJ hb hx hy hd

theorem strong_log_ratio (ht0 : t ≤ 1/2) (ht : ∀ i ∈ X, ∀ j ∈ Y, Susc.corr J β i j ≤ t)
    (z : Spin (TorusSite d L)) :
    let p := pin J h β I τ
    |Real.log (prob p z (X ∪ Y)) - Real.log (prob p z X * prob p z Y)| ≤
      X.card * (Y.card * (8 * t)) := by
  let p := pin J h β I τ
  let f := fun B => Real.log (prob p z B)
  have he : |f (X ∪ Y) - f X - (f Y - f ∅)| ≤
      X.card * (Y.card * (8 * t)) := by
    apply mixed f hd
    intro i hi j hj A ha h₁ h₂
    have hn : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e.symm ▸ hj)
    exact (strong_second hl hJ hb I τ z (hx hi) (hy hj) hn ((ht i hi j hj).trans ht0)
      (ha.trans (Finset.union_subset hx hy)) h₁ h₂).trans
      (mul_le_mul_of_nonneg_left (ht i hi j hj) (by norm_num))
  have hu : 0 < prob p z X := mass_positive J h β I X τ hx _
  have hv : 0 < prob p z Y := mass_positive J h β I Y τ hy _
  unfold f at he
  rw [prob_empty p z (pin_one _ _ _ _ _),Real.log_one,sub_zero,sub_sub] at he
  dsimp only
  rw [Real.log_mul hu.ne' hv.ne']
  exact he

theorem strong_ratio (ht0 : t ≤ 1/2) (ht : ∀ i ∈ X, ∀ j ∈ Y, Susc.corr J β i j ≤ t)
    {ε : ℝ} (he : Real.exp (X.card * (Y.card * (8 * t))) - 1 ≤ ε)
    (x : Spin ↥X) (y : Spin ↥Y) :
    let p := pin J h β I τ
    |Ent.mass p (fun u => (view X u,view Y u)) (x,y) -
      Ent.mass p (view X) x * Ent.mass p (view Y) y| ≤
      ε * (Ent.mass p (view X) x * Ent.mass p (view Y) y) := by
  let z := fill X (fill Y τ y) x
  have ha : view X z = x := view_fill _ _ _
  have hb' : view Y z = y := by
    funext i
    exact (fill_out _ _ _ i.val (fun h => Finset.disjoint_left.mp hd h i.property)).trans
      (congrFun (view_fill Y τ y) i)
  dsimp only
  rw [← ha,← hb',mass_union]
  exact density (mass_positive _ _ _ _ _ _ (Finset.union_subset hx hy) _)
    (mul_pos (mass_positive _ _ _ _ _ _ hx _) (mass_positive _ _ _ _ _ _ hy _))
    (strong_log_ratio hl hJ hb τ hx hy hd ht0 ht z) he

end

variable {d L a : ℕ} {J h β : ℝ}
    (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)

theorem direct_exp {I X Y : Finset (TorusSite d L)} (hx : X ⊆ I) (hy : Y ⊆ I)
    (n : ℕ) :
    Real.exp (X.card * (Y.card * (8*(1/2)^n))) ≤
      Real.exp ((I.card:ℝ)^2*8*(1/2)^n) := by
  have h1 : (X.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hx
  have h2 : (Y.card:ℝ) ≤ I.card := by exact_mod_cast Finset.card_le_card hy
  apply Real.exp_le_exp.mpr
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

include hl hJ hb
theorem field_step (h : ℝ) (hc : ∀ i j : TorusSite d L, ∀ n : ℕ,
    n*a ≤ torusDepth i j → Susc.corr J β i j ≤ (1/2)^n) :
    Geo.Direct a (Test (d := d) (L := L) J h β) := by
  intro I X Y hx hy hd n hn0 hn ε he he' hex c _ hX hY A W ht
  obtain ⟨τ,F,rfl,rfl⟩ := ht
  have hs : (1/2:ℝ)^n ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show 1 ≤ n from hn0)
  have hr := strong_ratio (h := h) hl hJ hb τ hx hy hd hs
    (fun i hi j hj => hc i j n (hn i hi j hj))
    ((sub_le_sub (direct_exp hx hy n) le_rfl).trans hex)
  apply (Ent.quasi (pin J h β I τ) (view X) (view Y) (fun x => F x ^ 2)
    (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _) (fun _ => sq_nonneg _) he he' hr).trans
  rw [mul_assoc,mul_add c]
  exact mul_le_mul_of_nonneg_left (add_le_add (child J h β hx τ F hX) (child J h β hy τ F hY))
    (div_nonneg (by linarith) (by linarith))

end
end IsingStability.Stopped.Wing
