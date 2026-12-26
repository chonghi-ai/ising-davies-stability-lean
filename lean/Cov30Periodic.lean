import Cov30Physical

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

variable {d L : ℕ} {J β : ℝ}

def spinCov {V : Type} [Fintype V] [DecidableEq V] (μ : Spin V → ℝ) (i j : V) :=
    (∑ x, μ x * (spinSign (x i) * spinSign (x j))) -
      (∑ x, μ x * spinSign (x i)) * (∑ x, μ x * spinSign (x j))

theorem spinCov_eq (hJ : 0 ≤ J) (I : Finset (TorusSite d L)) (g : ↥I → ℝ) (i j : ↥I) :
    spinCov (bdLaw (bdMatrix J I) ((1+4*d*J)*β) g) i j =
    covariance (coupling J β I) Finset.univ g j i := by
  unfold spinCov covariance pair mag
  simp_rw [bdLaw_E J β I hJ]

theorem coupling_properties (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (I : Finset (TorusSite d L)) :
    (∀ i j, coupling J β I i j = coupling J β I j i) ∧ (∀ i, coupling J β I i i = 0) ∧
    (∀ i j, 0 ≤ coupling J β I i j) := by
  refine ⟨fun i j => by rw [coupling,coupling,bdAdj_symm I i j],
    fun i => by simp [coupling,bdAdj,torusNbr_loopless hl],fun i j => ?_⟩
  unfold coupling bdAdj
  rw [Matrix.of_apply]
  split <;> positivity

theorem periodic_scaled (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (g : ↥(bdAll d L) → ℝ) (i j : ↥(bdAll d L)) :
    let μ := bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g
    0 ≤ spinCov μ i j ∧ spinCov μ i j ≤
      (1-(∑ x, μ x * spinSign (x j))^2) * Susc.corr J β i.val j.val := by
  dsimp only
  rw [spinCov_eq hJ,bdLaw_E J β _ hJ,← torus_pair J β i j]
  obtain ⟨hs,hd,hc⟩ := coupling_properties hl hJ hb (bdAll d L)
  exact scaled_cov _ _ g hs hd hc (Finset.mem_univ _) (Finset.mem_univ _)

theorem periodic_abs (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (g : ↥(bdAll d L) → ℝ) (i j : ↥(bdAll d L)) :
    |spinCov (bdLaw (bdMatrix J (bdAll d L)) ((1+4*d*J)*β) g) i j| ≤
      Susc.corr J β i.val j.val := by
  rw [spinCov_eq hJ,← torus_pair J β i j]
  obtain ⟨hs,hd,hc⟩ := coupling_properties hl hJ hb (bdAll d L)
  exact abs_cov _ _ g hs hd hc (Finset.mem_univ _) (Finset.mem_univ _)

end
end IsingStability.Stopped.DSS
