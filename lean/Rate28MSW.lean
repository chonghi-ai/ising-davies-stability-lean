import Rate28All

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free Free.SL
variable {d L : ℕ} {J β K κ : ℝ}

def Kcrit (d : ℕ) := (criticalBeta d 1).toReal

theorem same_scale (d : ℕ) (J β : ℝ) : slabMStar d J β = slabMStar d 1 (β*J) := by
  unfold slabMStar
  apply iInf_congr
  intro m
  let i : ↥(cube d m) := ⟨0,zero_in _ _⟩
  rw [← ghost_centre J β i rfl,← ghost_centre 1 (β*J) i rfl,mul_one]

theorem threshold_scale (hd : 2 ≤ d) (hJ : 0 < J) :
    (criticalBeta d J).toReal * J = Kcrit d := by
  have h₁ := Pei.real_critical hd (J := 1) zero_lt_one
  have hj := Pei.real_critical hd hJ
  apply le_antisymm
  · apply h₁.2
    intro k hk
    have hp : 0 < slabMStar d J (k/J) := by
      rw [same_scale,div_mul_cancel₀ _ hJ.ne']
      exact hk.2
    exact (le_div_iff₀ hJ).mp (hj.1 ⟨div_nonneg hk.1 hJ.le,hp⟩)
  · apply (div_le_iff₀ hJ).mp
    apply hj.2
    intro b hb
    have hp := hb.2
    rw [same_scale] at hp
    exact (div_le_iff₀ hJ).mpr (h₁.1 ⟨mul_nonneg hb.1 hJ.le,hp⟩)

theorem phase_iff (hd : 2 ≤ d) (hJ : 0 < J) (hb : 0 ≤ β) :
    criticalBeta d J ≤ ENNReal.ofReal β ↔ Kcrit d ≤ β*J := by
  rw [ENNReal.le_ofReal_iff_toReal_le (Pei.finite hd hJ) hb, ← threshold_scale hd hJ,
    mul_le_mul_iff_left₀ hJ]

theorem uniform_gap (hd : 2 ≤ d) (hk : Kcrit d ≤ K) (hl : 3 ≤ L) :
    mswSpectralGap d L K ≤ 256*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hb : 0 ≤ K := ENNReal.toReal_nonneg.trans hk
  have he := (phase_iff hd (J := 1) zero_lt_one hb).mpr (by simpa using hk)
  simpa only [mul_one] using full_gap (by omega : 1 ≤ d) hl zero_le_one hb he

theorem msw (hd : 2 ≤ d) : MSWInput d (Kcrit d) :=
  ⟨256*(d:ℝ)^4, by positivity, 3, fun _ hk _ hl _ _ => uniform_gap hd hk hl⟩

theorem uniform_time (hd : 2 ≤ d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Kcrit d ≤ β*J) (hl : 3 ≤ L) :
    slowScale (Real.log 2 / (256*(d:ℝ)^4)) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  slow_of_spectral_bound d hl J β κ hJ hb hk (by positivity) (uniform_gap hd he hl)

theorem fails_both (hd : 2 ≤ d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : Kcrit d ≤ β*J) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 β κ) ∧
    ¬ HasPolyTime d (classicalQuarterTime d J 0 β) :=
  msw_no_poly (msw hd) J β κ hJ hb hk he

end
end IsingStability.Stopped.Susc.Rate
