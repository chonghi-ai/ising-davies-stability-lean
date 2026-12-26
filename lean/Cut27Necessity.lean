import Cut27Box
import Plus27Region

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d : ℕ} {J h β βc κ : ℝ}

/-- Real critical points specified by their defining property. -/
theorem critical_nonsummable (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc) :
    ¬Summable (G (d := d) (βc*J)) :=
  glb_critical hJ hc fun _ hb => cut hJ hb

theorem static (hJ : 0 ≤ J) (hb : 0 ≤ β) (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    StaticInput d J β :=
  excluded_static hJ hb (fun _ h => cut hJ h) he

theorem below_of_summable (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hs : Summable (G (d := d) (β*J))) : ENNReal.ofReal β < criticalBeta d J := by
  by_contra! he
  obtain ⟨hc,hb'⟩ := excluded_glb hb he
  exact nonsummable_mono (mul_nonneg ENNReal.toReal_nonneg hJ) (mul_le_mul_of_nonneg_right hb' hJ)
    (critical_nonsummable hJ hc) hs

theorem critical_pos (hd : 0 < d) (hJ : 0 ≤ J) : 0 < criticalBeta d J :=
  criticalBeta_pos hd hJ fun _ h => cut hJ h

theorem critical_chain (hJ : 0 ≤ J) : criticalBeta 1 J = ⊤ :=
  criticalBeta_chain hJ fun _ h => cut hJ h

theorem necessary (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 :=
  cut_region hd hJ hb hk (fun _ h => cut hJ h) hp

theorem necessary_stable (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hs : StableForAllBudgets d J h β κ) :
    ENNReal.ofReal β < criticalBeta d J ∨ h ≠ 0 :=
  necessary hd hJ hb hk ((finite_volume_equivalences J h β κ hd hJ hb hk).2.mpr
    ((fixed_range_iff_weighted J h β κ hd hJ hb hk).mpr hs))

theorem necessary_finite (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hc : 2 ≤ d → IsGLB (orderedSet d J) βc)
    (hp : HasPolyTime d (gibbsHalfTime d J h β κ)) : IsingRegion d h β βc := by
  by_cases h₁ : d = 1
  · exact Or.inl h₁
  exact finite_region hd hJ hb hk (hc (by omega)) (fun _ h => cut hJ h) hp

end
end IsingStability.Stopped.Susc.Free.SL
