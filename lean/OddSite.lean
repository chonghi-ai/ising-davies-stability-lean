import SiteLocality

/-!
# Decay at a single odd site

The jump term vanishes on every Z-odd observable. In the product
basis a nonzero entry must have unequal spins at the site, whereas
the jump can feed only entries with equal spins. Subtracting the
uniform heat-bath floor leaves a nonnegative diagonal damping term.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def rateFloor (d : ℕ) (J h β : ℝ) : ℝ :=
  (1 + Real.exp (2 * β * (2 * d * J + |h|)))⁻¹

theorem rateFloor_pos (d : ℕ) (J h β : ℝ) : 0 < rateFloor d J h β := by
  unfold rateFloor
  positivity

def dephasingRate (d : ℕ) (J h β κ : ℝ) : ℝ := 2 * κ + rateFloor d J h β

theorem dephasingRate_pos (d : ℕ) (J h β κ : ℝ) (hk : 0 ≤ κ) :
    0 < dephasingRate d J h β κ :=
  add_pos_of_nonneg_of_pos (by positivity) (rateFloor_pos d J h β)

variable {d L : ℕ} (J h β κ : ℝ)

def siteDamping (i : TorusSite d L) (σ : Spin (TorusSite d L)) : ℝ :=
  (isingRate β (torusLoss J h i σ) - rateFloor d J h β) / 2

theorem torus_rate_floor (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (i : TorusSite d L) (σ : Spin (TorusSite d L)) :
    rateFloor d J h β ≤ isingRate β (torusLoss J h i σ) :=
  graphRate_floor torusNbr h hJ hb d i (torusNbr_card hL i) σ

theorem siteDamping_nonneg (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (i : TorusSite d L) (σ : Spin (TorusSite d L)) :
    0 ≤ siteDamping J h β i σ :=
  div_nonneg (sub_nonneg.mpr (torus_rate_floor J h β hL hJ hb i σ)) (by norm_num)

variable (i : TorusSite d L)

/-- The single-site formula on the whole odd subspace. -/
theorem torusSiteGen_odd (g : Block (Spin (TorusSite d L))) (hg : spinAd i true g = -g) :
    observableDual (torusSiteGen J h β κ i) g =
      -(Matrix.diagonal (fun σ => (siteDamping J h β i σ : ℂ)) * g +
        g * Matrix.diagonal (fun σ => (siteDamping J h β i σ : ℂ))) -
      dephasingRate d J h β κ • g := by
  have hz (σ τ : Spin (TorusSite d L)) (he : σ i = τ i) : g σ τ = 0 := by
    have ha : spinAd i true g σ τ = -g σ τ := by rw [hg, Matrix.neg_apply]
    rw [spinAd_Z_apply, ite_eq_left he] at ha
    exact neg_eq_self.mp ha.symm
  ext σ τ
  rw [torusSiteGen_entry, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  by_cases he : σ i = τ i
  · have hf := hz (fullFlip i σ) (fullFlip i τ) ((fullFlip_agree i i σ τ).mpr he)
    simp [hz σ τ he, hf]
  · simp only [he, false_and, ↓reduceIte, siteDamping, dephasingRate, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring

theorem odd_site_action (O : Block (Spin (TorusSite d L))) :
    let g := spinAd i true O - O
    observableDual (torusSiteGen J h β κ i) g =
      -(Matrix.diagonal (fun σ => (siteDamping J h β i σ : ℂ)) * g +
        g * Matrix.diagonal (fun σ => (siteDamping J h β i σ : ℂ))) -
      dephasingRate d J h β κ • g := by
  apply torusSiteGen_odd
  rw [map_sub, spinAd_involutive, neg_sub]

end
end IsingStability.Stopped
