import RegionKraus
import Ancilla
import Sandwich

/-! # Positivity under arbitrary finite ancilla extensions

Every ancillary matrix block is kept, including coherences between distinct labels.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Classical Matrix
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable {W : Type} (p : Spin ↥A → W)

private theorem kraus_sum_psd {U I : Type} [Fintype U] (s : Finset I)
    (g : I → Block U) (hg : ∀ i, psd (g i)) : psd (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact psd_zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact psd_add (hg i) ih

private def krausLift (B : Type) {U : Type} (K : Block U) : Block (B × U) :=
  Matrix.of fun i j => if i.1 = j.1 then K i.2 j.2 else 0

private theorem krausLift_block {B U : Type} [Fintype B] [Fintype U] (K : Block U)
    (M : Block (B × U)) (a b : B) :
    ampBlock a b (krausLift B K * M * (krausLift B K)ᴴ) =
      K * ampBlock a b M * Kᴴ := by
  ext i j
  simp [ampBlock_apply,Matrix.mul_apply,Fintype.sum_prod_type,krausLift,
    Matrix.conjTranspose_apply,apply_ite star,ite_mul,mul_ite]

theorem regionXi_amp_psd (hl : 3 ≤ L) (hm : SectorMatch κ A p)
    {B : Type} [Fintype B] (M : Block (B × Spin ↥A)) (hM : psd M) :
    psd (amp B (regionXi J h β A p) M) := by
  let K (c : W) (y : Spin ↥(activeSites A)) := krausLift B (regionKraus J h β A p c y)
  have ha : amp B (regionXi J h β A p) M =
      ∑ c ∈ Finset.univ.image p, ∑ y, K c y * M * (K c y)ᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [amp_apply, regionXi_kraus J h β κ A p hl hm]
    change _ = ampBlock a b (∑ c ∈ Finset.univ.image p, ∑ y, K c y * M * (K c y)ᴴ) i j
    simp only [map_sum,K,krausLift_block]
  rw [ha]
  exact kraus_sum_psd _ _ fun c => kraus_sum_psd _ _ fun y => psd_sandwich (K c y) hM

theorem regionXi_amp_trace (hm : SectorMatch κ A p)
    {B : Type} [Fintype B] (M : Block (B × Spin ↥A)) :
    matrixTrace _ (amp B (regionXi J h β A p) M) = matrixTrace _ M := by
  rw [matrixTrace_apply,matrixTrace_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun b _ =>
    regionKraus_preserves_trace J h β κ A p hm (ampBlock b b M)

theorem regionXi_cptp (hl : 3 ≤ L) (hm : SectorMatch κ A p)
    {B : Type} [Fintype B] (M : Block (B × Spin ↥A)) :
    (psd M → psd (amp B (regionXi J h β A p) M)) ∧
      matrixTrace _ (amp B (regionXi J h β A p) M) = matrixTrace _ M :=
  ⟨regionXi_amp_psd J h β κ A p hl hm M, regionXi_amp_trace J h β κ A p hm M⟩

end
end IsingStability.Stopped

