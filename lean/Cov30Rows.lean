import Cov30Uniform

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Susc.Free.SL
variable {d L r : ℕ} {J β : ℝ} (h : ℝ)

theorem periodic_swing (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (g : ↥(bdAll d L) → ℝ) (z : Spin ↥(bdAll d L)) (i j : ↥(bdAll d L)) :
    swing (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) z i j ≤
      Susc.corr J β i.val j.val :=
  swing_bound _ z i j (law_pos _ _ _) (law_sum _ _ _) (periodic_scaled hl hJ hb g i j)

theorem frozen_swing (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (z : Spin ↥I) (i j : ↥I) :
    swing (frozenGibbs J h β I τ) z i j ≤ Susc.corr J β i.val j.val :=
  swing_bound _ z i j (frozenGibbs_pos _ _ _ _ _) (frozenGibbs_sum _ _ _ _ _)
    (frozen_scaled h hl hJ hb I τ i j)

theorem shell_row (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : test d r (β*J) < 1)
    (I : Finset (TorusSite d L)) (j : ↥I)
    (F : ↥I → ℝ) (he : ∀ i : ↥I, F i ≤ Susc.corr J β i.val j.val) :
    ∑ i, F i ≤ (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) := by
  have hh (i : ↥I) : F i ≤ Susc.corr J β j.val i.val := by
    apply (he i).trans_eq
    unfold Susc.corr
    exact Finset.sum_congr rfl fun x _ => by rw [mul_comm (spinSign (x i.val))]
  calc
    _ ≤ ∑ i : ↥I, Susc.corr J β j.val i.val := Finset.sum_le_sum fun i _ => hh i
    _ = ∑ i ∈ I, Susc.corr J β j.val i := by
      exact Finset.sum_bij (fun i _ => i.val) (fun i _ => i.property)
        (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩)
        (fun _ _ => rfl)
    _ ≤ ∑ i, Susc.corr J β j.val i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => Susc.corr_nonneg hJ hb _ i)
    _ ≤ _ := row_limit hl (mul_nonneg hb hJ) ht j.val

theorem periodic_row (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : test d r (β*J) < 1)
    (g : ↥(bdAll d L) → ℝ) (z : Spin ↥(bdAll d L)) (j : ↥(bdAll d L)) :
    ∑ i, swing (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) z i j ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  shell_row hl hJ hb ht _ j _ (fun i => periodic_swing hl hJ hb g z i j)

theorem frozen_row (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : test d r (β*J) < 1)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (z : Spin ↥I) (j : ↥I) :
    ∑ i, swing (frozenGibbs J h β I τ) z i j ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  shell_row hl hJ hb ht _ j _ (fun i => frozen_swing h hl hJ hb I τ z i j)

theorem periodic_cov_row (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : test d r (β*J) < 1)
    (g : ↥(bdAll d L) → ℝ) (j : ↥(bdAll d L)) :
    ∑ i, |spinCov (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) i j| ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  shell_row hl hJ hb ht _ j _ (fun i => periodic_abs hl hJ hb g i j)

theorem frozen_cov_row (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ht : test d r (β*J) < 1)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (j : ↥I) :
    ∑ i, |spinCov (frozenGibbs J h β I τ) i j| ≤
      (2*(r:ℝ)+3)^d / (1 - test d r (β*J)) :=
  shell_row hl hJ hb ht _ j _ (fun i => frozen_abs h hl hJ hb I τ i j)

end
end IsingStability.Stopped.DSS
