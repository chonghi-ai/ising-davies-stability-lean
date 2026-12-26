import ClockGridMarginal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The common interval seed carries actual Lebesgue probability -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


def seedLaw : Measure Seed := Measure.comap Subtype.val (volume : Measure ℝ)

theorem seed_apply (s : Set Seed) :
    seedLaw s = volume ((Subtype.val : Seed → ℝ) '' s) :=
  (MeasurableEmbedding.subtypeVal measurableSet_Ico).comap_apply _ _

theorem seed_unit : seedLaw Set.univ = 1 := by
  rw [seed_apply,Set.image_univ,Subtype.range_val,Real.volume_Ico]
  simp

instance seed_probability : IsProbabilityMeasure seedLaw := ⟨seed_unit⟩

theorem Cover.volume_le {E : Seed → Prop} {ε : ℝ} (hE : Cover E ε) :
    seedLaw {t | E t} ≤ ENNReal.ofReal ε := by
  obtain ⟨X,hX,u,w,hw,hs,he,hc⟩ := hE
  rw [seed_apply]
  have hsub : (Subtype.val : Seed → ℝ) '' {t | E t} ⊆ ⋃ i, Set.Ico (u i) (u i + w i) := by
    rintro y ⟨t,ht,rfl⟩
    exact Set.mem_iUnion.mpr (hc t ht)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal he)
  rw [ENNReal.ofReal_tsum_of_nonneg hw hs]
  simp [Real.volume_Ico]

theorem Null.volume_zero {E : Seed → Prop} (hE : Null E) :
    seedLaw {t | E t} = 0 := by
  let a := (seedLaw {t | E t}).toReal
  have ha : ENNReal.ofReal a = seedLaw {t | E t} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h : a ≤ 0 := by
    by_contra! hp
    have hu := (hE (a/2) (by positivity)).volume_le
    rw [← ha] at hu
    exact (ENNReal.ofReal_lt_ofReal_iff hp |>.mpr (half_lt_self hp)).not_ge hu
  rw [← ha, ENNReal.ofReal_of_nonpos h]

theorem seed_ae (hd : 0 < d) (S : Schedule d J h β) :
    ∀ᵐ t ∂seedLaw, ∀ R q, S.path R t (asSpan q) = S.localState R t q := by
  rw [ae_iff]
  simp only [not_forall]
  exact (S.regular_sampling hd).1.volume_zero

end ClockGrid
end
end IsingStability.Stopped
