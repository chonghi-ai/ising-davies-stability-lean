import Cov30Reweight
import Wing30Floor
import Rows29Uniform

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Filter Topology Wing
variable {d L : ℕ} {J h β : ℝ}

theorem tilt_full (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (g : ↥(bdAll d L) → ℝ) (z : Spin ↥(bdAll d L)) (i j : ↥(bdAll d L))
    (q : ℝ) (hq : 0 < q) :
    let μ := bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g
    q * |two μ z i j - one μ z i * one μ z j| ≤
      (one μ z j + q * two μ z i j) * (1 + q * one μ z i) * Susc.corr J β i.val j.val := by
  obtain ⟨D,hd,he,hh⟩ := reweight (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g z i hq
  exact tilt_estimate _ _ z i j (fun x => (law_pos _ _ _ x).le)
    (fun x => (law_pos _ _ _ x).le) (law_sum _ _ _) (Susc.corr_nonneg hJ hb _ _)
    hq hd he hh (periodic_scaled hl hJ hb _ i j)

theorem tilt_frozen (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ z : Spin (TorusSite d L))
    {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (q : ℝ) (hq : 0 < q) :
    let μ := Wing.pin J h β I τ
    q * |two μ z i j - one μ z i * one μ z j| ≤
      (one μ z j + q * two μ z i j) * (1 + q * one μ z i) * Susc.corr J β i j := by
  let f (i : TorusSite d L) : ↥(bdAll d L) := ⟨i,Finset.mem_univ _⟩
  let w := view (bdAll d L) z
  have hm (k : TorusSite d L) (hk : k ∈ I) :
      Tendsto (fun n => one (bdPinLaw J h β I τ n) w (f k)) atTop
        (𝓝 (one (Wing.pin J h β I τ) z k)) := by
    unfold one
    rw [pin_eval]
    have he (y : Spin ↥I) : fill I τ y k = y ⟨k,hk⟩ := supportPatch_pos _ _ _ _ hk
    simp only [hit,he]
    exact bdPin_expectation J h β I τ hJ (fun y => if y ⟨k,hk⟩ = z k then 1 else 0)
  have hc : Tendsto (fun n => two (bdPinLaw J h β I τ n) w (f i) (f j)) atTop
      (𝓝 (two (Wing.pin J h β I τ) z i j)) := by
    unfold two
    rw [pin_eval]
    have he (y : Spin ↥I) : fill I τ y i = y ⟨i,hi⟩ := supportPatch_pos _ _ _ _ hi
    have hf (y : Spin ↥I) : fill I τ y j = y ⟨j,hj⟩ := supportPatch_pos _ _ _ _ hj
    simp only [hit,he,hf]
    exact bdPin_expectation J h β I τ hJ (fun y =>
      (if y ⟨i,hi⟩ = z i then 1 else 0) * (if y ⟨j,hj⟩ = z j then 1 else 0))
  exact le_of_tendsto_of_tendsto ((hc.sub ((hm i hi).mul (hm j hj))).abs.const_mul q)
    ((((hm j hj).add (hc.const_mul q)).mul ((tendsto_const_nhds (x := (1:ℝ))).add
      ((hm i hi).const_mul q))).mul_const (Susc.corr J β i j))
    (Eventually.of_forall fun n =>
      tilt_full hl hJ hb (bdPinField h β I τ n) w (f i) (f j) q hq)

end
end IsingStability.Stopped.DSS
