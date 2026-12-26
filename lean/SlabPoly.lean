import SlabObstruction
import Corollary73
import PolylogScale

/-! # The slab family violates both regional criteria of Corollary 7.3 -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {n N : ℕ} (d : ℕ) (J β κ : ℝ) (hd : 0 < d)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

def slabFamily (d : ℕ) : RegionClass (d+1) :=
  fun N A => ∃ n : ℕ, 1 ≤ n ∧ 2*n+5 ≤ N ∧ A = slabArea d N n

theorem slab_budget (a q : ℝ) (ha : 0 < a) (hq : 0 < q) (hN : 2*n+5 ≤ N) :
    a * regionLog (slabArea d N n).card ^ q ≤ polyTime (d+1) (2*1*n+3) a q := by
  have h := slabArea_card d hN
  rw [h,regionLog_of_pos _ (by positivity)]
  have hv : 3*(2*n+3)^d ≤ (2*1*n+3)^(d+1) := by
    rw [mul_one,pow_succ',Nat.mul_comm 3,Nat.mul_comm (2*n+3) _]
    exact Nat.mul_le_mul_left _ (by omega)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hq.le) ha.le
  · rw [← regionLog_of_pos _ (by positivity)]
    exact zero_le_one.trans (regionLog_ge_one _)
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hv) (Real.exp_pos _).le)

include hd hJ hb hk

theorem slab_no_poly (hm : 0 < slabMStar d J β) :
    ¬QuantumPoly (slabFamily d) J (2*J) β κ ∧
    ¬FrozenPoly (slabFamily d) J (2*J) β ∧
    ¬StrictQuantumPoly (slabFamily d) J (2*J) β κ := by
  suffices h : ¬QuantumPoly (slabFamily d) J (2*J) β κ by
    have hh := mt (corollary_73 (slabFamily d) J (2*J) β κ hJ hb hk).mpr h
    exact ⟨h,hh,mt (corollary_73_strict (slabFamily d) J (2*J) β κ hJ hb hk).mp hh⟩
  rintro ⟨a,q,ha,hq,hu⟩
  obtain ⟨c,hc,hl⟩ := slab_linear_eventual d J β κ hd hJ hb hk hm (1/2) (by norm_num) (by norm_num)
  have hs := (polyTime_slow (d+1) 1 a q ha hq).eventually_lt_const hc
  have hx := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨n,hn,h1,h2,h3⟩ := ((eventually_ge_atTop 1).and (hl.and (hs.and hx))).exists
  have ho : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hp := polyTime_pos (d+1) (2*1*n+3) a q (by omega) ha
  have hh := hu (2*n+5) (by omega) _ ⟨n,hn,le_rfl,rfl⟩
  have ht := (h1 _ le_rfl).trans_le (hh.trans (slab_budget d a q ha hq le_rfl))
  have hlow := ht.trans_le (le_mul_of_one_le_right hp.le h3)
  exact ((hlow.trans ((div_lt_iff₀ ho).mp h2)).not_ge)
    (mul_le_mul_of_nonneg_left (by linarith) hc.le)

end
end IsingStability.Stopped

