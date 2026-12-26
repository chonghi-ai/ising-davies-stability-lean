import Rows29Equiv
import BD29Decay
import DecayStability

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d L r : ℕ} {S : Finset (PhaseSite d)} {J h β κ K X : ℝ}

theorem decay_of_test (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (ht : test d r (β*J) < 1) (bd : BDInput) : AllRegionDecay d J h β κ :=
  rows_decay hJ hb hk (fun _ hl i => row_limit hl (mul_nonneg hb hJ.le) ht i) bd

theorem decay_of_sum (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hs : Summable (G (d := d) (β*J))) (bd : BDInput) : AllRegionDecay d J h β κ := by
  obtain ⟨_,ht⟩ := (test_eventual (mul_nonneg hb hJ.le) hs).exists
  exact decay_of_test hJ hb hk ht bd

theorem decay_of_shape (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (h0 : 0 ∈ S) (hp : S ⊆ cube d r) (ht : phi S (β*J) < 1) (bd : BDInput) :
    AllRegionDecay d J h β κ := by
  apply rows_decay (X := (↑(2*r+1 : ℕ) : ℝ)^d / (1-phi S (β*J))) hJ hb hk _ bd
  intro L hl i
  simp_rw [← periodic_pair]
  rw [le_div_iff₀ (sub_pos.mpr ht),mul_comm]
  exact row_all hl hp h0 (mul_nonneg hb hJ.le) i

theorem decay_of_sparse (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hs : SparseChi d J β) (bd : BDInput) : AllRegionDecay d J h β κ :=
  decay_of_sum hJ hb hk (summable_of_sparse (mul_nonneg hb hJ.le) hs) bd

theorem shell_LSI (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (ht : test d r (β*J) < 1) (bd : BDInput) (I : Finset (TorusSite d L))
    (τ : Spin (TorusSite d L)) :
    FrozenLSI J h β I τ (rowGamma d J β ((2*(r:ℝ)+3)^d / (1-test d r (β*J)))) :=
  row_frozen_LSI hl hJ hb (row_limit hl (mul_nonneg hb.le hJ) ht) bd I τ

theorem shell_TV (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 < β)
    (ht : test d r (β*J) < 1) (bd : BDInput) (I : Finset (TorusSite d L))
    (τ : Spin (TorusSite d L)) (x : Spin ↥I) {t : ℝ} (htm : 0 ≤ t) :
    frozenTV J h β I τ t x ≤ Real.sqrt ((I.card : ℝ) * Real.log (1 / rateFloor d J h β) / 2) *
      Real.exp (-(rateFloor d J h β *
        rowGamma d J β ((2*(r:ℝ)+3)^d / (1-test d r (β*J)))) * t) :=
  row_TV hl hJ hb (row_limit hl (mul_nonneg hb.le hJ) ht) bd I τ x htm

end
end IsingStability.Stopped.Susc.Free.SL
