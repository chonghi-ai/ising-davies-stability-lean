import Stability54

/-! The uniform stability theorem and its consequences at the physical critical value.
The parameter β in Model is real and nonnegative. The ray includes β = 0. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open Susc.Free.SL

variable {d : ℕ} {κ : ℝ}

/-- Theorem 1.2, including the vacuous family. -/
theorem characterization55 (hd : 0 < d) (hk : 0 ≤ κ) (F : Set Model) :
    Characterization d κ (criticalBeta d 1) F := by
  have ad : Region d (criticalBeta d 1) F → Stable d κ F := stable_of_region54 hd hk
  have ba : Relax d F → Region d (criticalBeta d 1) F :=
    fun b => necessary_family hd hk (.inl b)
  have ca : Rapid d κ F → Region d (criticalBeta d 1) F :=
    fun c => necessary_family hd hk (.inr c)
  exact ⟨⟨fun a => stable_relax hd hk (ad a), ba⟩,
    ⟨fun b => stable_rapid hk (ad (ba b)), fun c => stable_relax hd hk (ad (ca c))⟩,
    ⟨fun c => ad (ca c), stable_rapid hk⟩⟩

/-- The nonempty-family formulation used in the manuscript. -/
theorem allFamilies55 (hd : 0 < d) (hk : 0 ≤ κ) :
    AllFamilies d κ (criticalBeta d 1) :=
  fun F _ => characterization55 hd hk F

/-- Equation (1.6). The field threshold includes equality. -/
theorem ray_iff55 (hd : 0 < d) (hk : 0 ≤ κ) {J : ℝ} (hJ : 0 < J) (h : ℝ) :
    Stable d κ (ray J h) ↔ 2 * (d : ℝ) * J ≤ |h| :=
  ray_lift hd (critical_pos (J := 1) hd zero_le_one) (allFamilies55 hd hk) hJ h

/-- The witnesses can depend on β for each singleton. Below the threshold
they cannot be chosen simultaneously on the entire ray. -/
theorem weak_ray55 (hd : 0 < d) (hk : 0 ≤ κ) {J h : ℝ} (hJ : 0 < J)
    (hh : h ≠ 0) (hw : |h| < 2 * (d : ℝ) * J) :
    (∀ β : ℝ, ∀ hb : 0 ≤ β, Stable d κ ({⟨J, h, β, hJ, hb⟩} : Set Model)) ∧
      ¬ Stable d κ (ray J h) := by
  refine ⟨?_, fun hs => hw.not_ge ((ray_iff55 hd hk hJ h).mp hs)⟩
  intro β hb
  apply stable_of_region54 hd hk
  apply region_ray_truncated (J := J) (T := β) d (critical_pos (J := 1) hd zero_le_one) hh
  · exact Set.singleton_subset_iff.mpr ⟨rfl, rfl⟩
  · intro m hm
    obtain rfl := Set.mem_singleton_iff.mp hm
    exact le_rfl

/-- The critical value is infinite on the line. -/
theorem line_iff55 (hk : 0 ≤ κ) (F : Set Model) :
    Stable 1 κ F ↔ Bounded 1 F := by
  obtain ⟨ab, bc, cd⟩ := characterization55 one_pos hk F
  exact (ab.trans (bc.trans cd)).symm.trans (line_region_iff_bounded F)

/-- Common constants on the whole strip βJ ≤ K₀, including all real fields. -/
theorem line_interval55 (hk : 0 ≤ κ) (K₀ : ℝ) (h0 : 0 ≤ K₀) :
    Stable 1 κ {m | K m ≤ K₀} := by
  have ha := allFamilies55 one_pos hk
  rw [critical_chain (J := 1) zero_le_one] at ha
  exact line_lift ha K₀ h0

end
end IsingStability.Stopped.Family48
