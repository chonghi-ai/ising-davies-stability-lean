import Rows29Corollary

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d L r n : ℕ} {K J β q : ℝ} {S : Finset (PhaseSite d)}

theorem pair_all (hl : 3 ≤ L) (hK : 0 ≤ K) (hs : S ⊆ cube d r) (h0 : 0 ∈ S)
    (i j : TorusSite d L) (hn : n*(d*r+1) ≤ torusDepth i j) :
    pair K (periodic d L) i j ≤ phi S K ^ n := by
  rcases lt_or_ge (2*r+1) L with hr|hr
  · exact pair_power hl hr hK hs h0 i j hn
  have hu := hn.trans ((torus_depth_le_diameter i j).trans (Nat.mul_le_mul_left d (by omega : L/2 ≤ r)))
  have hz : n = 0 := by
    by_contra! hh
    have := (Nat.mul_le_mul_right (d*r+1) (show 1 ≤ n by omega)).trans hu
    omega
  rw [hz,pow_zero]
  exact pair_le_one _ _ _ _

theorem geometric (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) (hq : 0 < q) :
    ∀ᶠ r : ℕ in atTop, test d r (β*J) < q ∧
      (∀ z : PhaseSite d, ∀ i : Fin d, ∀ n : ℕ, n*(d*(r+1)+1) ≤ (z i).natAbs → G (β*J) z ≤ q^n) ∧
      (∀ L : ℕ, 3 ≤ L → ∀ i j : TorusSite d L, ∀ n : ℕ,
        n*(d*(r+1)+1) ≤ torusDepth i j → Susc.corr J β i j ≤ q^n) := by
  have hK := mul_nonneg hb hJ.le
  filter_upwards [(test_zero hK (below_sum hJ hb he)).eventually (gt_mem_nhds hq)] with r hr
  have hu (n : ℕ) : phi (cube d (r+1)) (β*J) ^ n ≤ q^n :=
    pow_le_pow_left₀ (phi_nonneg hK _) ((phi_test d r _).trans_le hr.le) n
  refine ⟨hr,fun z i n hn => (free_power hK (Finset.Subset.refl _) (zero_in _ _) z i hn).trans
    (hu n),fun L hl i j n hn => ?_⟩
  rw [← periodic_pair]
  exact (pair_all hl hK (Finset.Subset.refl _) (zero_in _ _) i j hn).trans (hu n)

theorem phase_vanishing (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔ Tendsto (fun r => test d r (β*J)) atTop (𝓝 0) :=
  ⟨fun he => test_zero (mul_nonneg hb hJ.le) (below_sum hJ hb he),
   fun ht => (phase_test hJ hb).mpr (ht.eventually (gt_mem_nhds zero_lt_one)).exists⟩

theorem shell_fail (hJ : 0 < J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (h0 : 0 ∈ S) : 1 ≤ phi S (β*J) :=
  not_lt.mp (fun ht => he.not_gt ((phase_shape hJ hb).mpr ⟨S,h0,ht⟩))

end
end IsingStability.Stopped.Susc.Free.SL
