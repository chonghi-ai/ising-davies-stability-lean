import RegionKrausCP
import RegionResults

/-! # Normalized operator sums in the two limiting cases -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Classical Matrix
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

def NormalizedRegionKraus : Prop :=
  (∀ M : Block (Spin ↥A), regionXi J h β A p M =
    ∑ c ∈ Finset.univ.image p, ∑ y, regionKraus J h β A p c y * M *
      (regionKraus J h β A p c y)ᴴ) ∧
  (∑ c ∈ Finset.univ.image p, ∑ y, (regionKraus J h β A p c y)ᴴ *
    regionKraus J h β A p c y) = 1

theorem normalized_region_kraus (hl : 3 ≤ L) (hm : SectorMatch κ A p) :
    NormalizedRegionKraus J h β A p :=
  ⟨regionXi_kraus J h β κ A p hl hm,regionKraus_complete J h β κ A p hl hm⟩

theorem spinLabel_kraus (hl : 3 ≤ L) : NormalizedRegionKraus J h β A id :=
  normalized_region_kraus J h β 0 A id hl (spinLabel_match 0 A)

theorem fieldLabel_kraus (hl : 3 ≤ L) : NormalizedRegionKraus J h β A (fieldLabel A) :=
  normalized_region_kraus J h β 0 A _ hl (fieldLabel_match A)

end
end IsingStability.Stopped
