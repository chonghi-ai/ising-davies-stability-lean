import Uniform55

/-! Clients see only the public import. Test the statements and their quantifiers. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open Susc.Free.SL
variable {d : ℕ} {κ J h : ℝ} {F : Set Model}

example (hd : 0 < d) (hk : 0 ≤ κ) (S : Set Model) :
    (Region d (criticalBeta d 1) S ↔ Relax d S) ∧
    (Relax d S ↔ Rapid d κ S) ∧ (Rapid d κ S ↔ Stable d κ S) :=
  characterization55 hd hk S

example (hd : 0 < d) (hk : 0 ≤ κ) :
    ∀ S : Set Model, S.Nonempty → Characterization d κ (criticalBeta d 1) S :=
  allFamilies55 hd hk

example (hd : 0 < d) (hk : 0 ≤ κ) :
    Region d (criticalBeta d 1) F ↔ Physical hd F :=
  (characterization55 hd hk F).1.trans (physical_iff hd).symm

example (hd : 0 < d) (hk : 0 ≤ κ) :
    Stable d κ F ↔ ((∀ x : ℝ, (x, (0:ℝ)) ∈ closure (imageKH F) →
      ENNReal.ofReal x < criticalBeta d 1) ∧
      ∃ M : ℝ, ∀ m ∈ F, 2 * (d : ℝ) * (m.β * m.J) - m.β * |m.h| ≤ M) := by
  obtain ⟨ab, bc, cd⟩ := characterization55 hd hk F
  exact (ab.trans (bc.trans cd)).symm

example (hd : 0 < d) (hk : 0 ≤ κ) (x : ℝ)
    (he : ENNReal.ofReal x = criticalBeta d 1)
    (hx : (x, (0:ℝ)) ∈ closure (imageKH F)) : ¬ Stable d κ F := by
  obtain ⟨ab, bc, cd⟩ := characterization55 hd hk F
  exact fun hs => ((ab.mpr (bc.mpr (cd.mpr hs))).1 x hx).ne he

example (hd : 0 < d) (hk : 0 ≤ κ) :
    Relax d ∅ ∧ Rapid d κ ∅ ∧ Stable d κ ∅ := by
  obtain ⟨ab, bc, cd⟩ := characterization55 hd hk ∅
  have b := ab.mp ⟨by simp [Avoids, imageKH], ⟨0, by simp⟩⟩
  exact ⟨b, bc.mp b, cd.mp (bc.mp b)⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (hJ : 0 < J) (field : ℝ) :
    Stable d κ {m | m.J = J ∧ m.h = field} ↔ |field| ≥ 2 * (d : ℝ) * J :=
  ray_iff55 hd hk hJ field

example (hd : 0 < d) (hk : 0 ≤ κ) (hJ : 0 < J)
    (he : |h| = 2 * (d : ℝ) * J) : Stable d κ (ray J h) :=
  (ray_iff55 hd hk hJ h).mpr he.ge

example : Stable 1 0 (ray 1 (-2)) ∧ Stable 1 0 (ray 1 2) := by
  constructor
  · exact (ray_iff55 one_pos le_rfl one_pos (-2)).mpr (by norm_num)
  · exact (ray_iff55 one_pos le_rfl one_pos 2).mpr (by norm_num)

example (hd : 0 < d) (hk : 0 ≤ κ) (hJ : 0 < J) (hh : 0 < |h|)
    (hw : |h| < 2 * (d : ℝ) * J) :
    (∀ β : ℝ, ∀ hb : 0 ≤ β, Stable d κ ({⟨J,h,β,hJ,hb⟩} : Set Model)) ∧
    ¬ Stable d κ (ray J h) :=
  weak_ray55 hd hk hJ (abs_pos.mp hh) hw

example (hd : 0 < d) (hk : 0 ≤ κ) (hJ : 0 < J) (hh : h ≠ 0)
    (hw : |h| < 2 * (d : ℝ) * J) :
    Stable d κ ({⟨J,h,0,hJ,le_rfl⟩} : Set Model) :=
  (weak_ray55 hd hk hJ hh hw).1 0 le_rfl

example (hd : 0 < d) (hk : 0 ≤ κ) (hJ : 0 < J)
    (hh : 2 * (d : ℝ) * J ≤ |h|) (B : ℝ) (hB : 0 < B) :
    ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, 0 ≤ β → ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        AllPerturbations d L J h β κ ε B (C * ((L^d : ℕ) : ℝ)) c := by
  obtain ⟨e,C,c,he,hC,hc,hall⟩ := (ray_iff55 hd hk hJ h).mpr hh B hB
  exact ⟨e,C,c,he,hC,hc,fun β hb => hall ⟨J,h,β,hJ,hb⟩ ⟨rfl,rfl⟩⟩

example (hk : 0 ≤ κ) (S : Set Model) :
    Stable 1 κ S ↔ ∃ M : ℝ, ∀ m ∈ S, 2 * K m - H m ≤ M := by
  simpa only [Bounded, deficit, Nat.cast_one, mul_one] using line_iff55 hk S

example (hk : 0 ≤ κ) :
    ∀ K₀ : ℝ, 0 ≤ K₀ → Stable 1 κ {m | m.β * m.J ≤ K₀} :=
  line_interval55 hk

example : Stable 1 0 {m | K m ≤ 0} := line_interval55 le_rfl 0 le_rfl

example (hk : 0 ≤ κ) (K₀ B : ℝ) (h0 : 0 ≤ K₀) (hB : 0 < B) :
    ∃ e C c : ℝ, 0 < e ∧ 0 < C ∧ 0 < c ∧
      ∀ j a β : ℝ, 0 < j → 0 ≤ β → β * j ≤ K₀ → ∀ L : ℕ, 3 ≤ L →
        AllPerturbations 1 L j a β κ 0 B (C * ((L^1 : ℕ) : ℝ)) c ∧
        AllPerturbations 1 L j a β κ e B (C * ((L^1 : ℕ) : ℝ)) c := by
  obtain ⟨e,C,c,he,hC,hc,hall⟩ := line_interval55 hk K₀ h0 B hB
  refine ⟨e,C,c,he,hC,hc,?_⟩
  intro j a β hj hb hK L hL
  have step := hall ⟨j,a,β,hj,hb⟩ hK L hL
  exact ⟨step 0 le_rfl he.le, step e he.le le_rfl⟩

example (x : ℝ) : ENNReal.ofReal x < criticalBeta 1 1 := by
  rw [critical_chain (J := 1) zero_le_one]
  exact ENNReal.ofReal_lt_top

example (t : ℝ) (ht : 0 ≤ t) (p : Table53 1) (hp : p 0 = 1/2)
    (hs : ∀ j : Fin (2*1+1), 1 ≤ j.val → p j = 1) :
    tableGap53 1 3 le_rfl t p ≤ (3/2:ℝ) * Real.exp (-((1/2)/2)*t) :=
  saturated_gap54 one_pos le_rfl (by norm_num : (0:ℝ) ≤ 1/2) hp.ge
    (hp.le.trans (by norm_num)) hs t ht

example (t : ℝ) (ht : 0 ≤ t) :
    tableGap53 1 3 le_rfl t (fun _ => 1) ≤ (3/2:ℝ) * Real.exp (-(1/2)*t) :=
  saturated_gap54 one_pos le_rfl zero_le_one le_rfl le_rfl (fun _ _ => rfl) t ht

end
end IsingStability.Stopped.Family48
