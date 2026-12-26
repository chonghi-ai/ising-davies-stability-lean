import Cov30Periodic

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Filter Topology
variable {d L : ℕ} {J β : ℝ} (h : ℝ)

theorem cov_limit (hJ : 0 ≤ J) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (i j : ↥I) :
    Tendsto (fun n => spinCov (bdPinLaw J h β I τ n) ⟨i.val,Finset.mem_univ _⟩
      ⟨j.val,Finset.mem_univ _⟩) atTop (𝓝 (spinCov (frozenGibbs J h β I τ) i j)) :=
  (bdPin_expectation J h β I τ hJ (fun x => spinSign (x i)*spinSign (x j))).sub
    ((bdPin_expectation J h β I τ hJ (fun x => spinSign (x i))).mul
      (bdPin_expectation J h β I τ hJ (fun x => spinSign (x j))))

theorem frozen_scaled (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (i j : ↥I) :
    0 ≤ spinCov (frozenGibbs J h β I τ) i j ∧
    spinCov (frozenGibbs J h β I τ) i j ≤
      (1-(∑ x, frozenGibbs J h β I τ x * spinSign (x j))^2) * Susc.corr J β i.val j.val := by
  have hu (n : ℕ) := periodic_scaled hl hJ hb (bdPinField h β I τ n)
    ⟨i.val,Finset.mem_univ _⟩ ⟨j.val,Finset.mem_univ _⟩
  have hv := cov_limit (β := β) h hJ I τ i j
  exact ⟨ge_of_tendsto hv (Eventually.of_forall fun n => (hu n).1),
    le_of_tendsto_of_tendsto hv
      (((tendsto_const_nhds (x := (1:ℝ))).sub
        ((bdPin_expectation J h β I τ hJ (fun x => spinSign (x j))).pow 2)).mul_const (Susc.corr J β i.val j.val))
      (Eventually.of_forall fun n => (hu n).2)⟩

theorem frozen_abs (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (i j : ↥I) :
    |spinCov (frozenGibbs J h β I τ) i j| ≤ Susc.corr J β i.val j.val :=
  le_of_tendsto (cov_limit (β := β) h hJ I τ i j).abs (Eventually.of_forall fun n =>
    periodic_abs hl hJ hb (bdPinField h β I τ n) ⟨i.val,Finset.mem_univ _⟩
      ⟨j.val,Finset.mem_univ _⟩)

theorem frozen_bound (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) (i j : ↥I) (_hne : i ≠ j) :
    |(∑ x, frozenGibbs J h β I τ x * (spinSign (x i) * spinSign (x j))) -
      (∑ x, frozenGibbs J h β I τ x * spinSign (x i)) *
      (∑ x, frozenGibbs J h β I τ x * spinSign (x j))| ≤ Susc.corr J β i.val j.val :=
  frozen_abs h hl hJ hb I τ i j

end
end IsingStability.Stopped.DSS
