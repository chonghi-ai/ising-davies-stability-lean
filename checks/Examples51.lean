import Dephasing51

/-! Public uses with no auxiliary family hypothesis. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L : ℕ} {F : Set Model} {M κ : ℝ} (m : Model)

example (hk : 0 ≤ κ) (h : Bounded d F) :
    ∃ M : ℝ, UniformDephasing d κ F M := uniform_dephasing hk h

example (M : ℝ) : 0 < 2 * (0 : ℝ) + (1 + Real.exp (2 * M))⁻¹ / 2 :=
  commonRate_pos le_rfl M

example (h : deficit d m = M) : resetFloor (deficit d m) = resetFloor M :=
  congrArg resetFloor h

example : resetFloor 0 = 1/2 ∧ commonRate 0 0 = 1/4 := by
  norm_num [resetFloor, commonRate]

example (h : 0 ≤ m.h) : sectorRate d m false = resetFloor (deficit d m) := by
  simp [sectorRate, deficit, H, abs_of_nonneg h, spinSign, sub_eq_add_neg]

example (h : m.h ≤ 0) : sectorRate d m true = resetFloor (deficit d m) := by
  simp [sectorRate, deficit, H, abs_of_nonpos h, spinSign, sub_eq_add_neg]

example (hb : m.β = 0) (b : Bool) : sectorRate d m b = 1/2 := by
  norm_num [sectorRate, resetFloor, K, hb]

example (hh : m.h = 0) : sectorRate d m false = sectorRate d m true := by
  simp [sectorRate, hh]

variable (hL : 3 ≤ L) (i : TorusSite d L) (O : Block (Spin (TorusSite d L)))

include hL in
example (hg : spinAd i true O = -O) :
    let α := pairedRate d m κ
    let R := Matrix.diagonal (fun σ => (sectorDamping m κ α i σ : ℂ))
    R.PosSemidef ∧ observableDual (torusSiteGen m.J m.h m.β κ i) O =
      -(R * O + O * R) - α • O :=
  ⟨sectorDamping_psd hL m κ _ le_rfl i, sector_odd m κ _ i O hg⟩

include hL in
example (u : UniformDephasing d 0 F M) (hm : m ∈ F) :
    (Matrix.diagonal (fun σ => (sectorDamping m 0 (commonRate 0 M) i σ : ℂ))).PosSemidef :=
  (u.odd m hm hL i).1

variable {A : Type} (P : A → TorusSite d L → Prop)
    (G : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hG : ∀ a, IsGKLS (G a))
    (ε T : ℝ) (he : 0 ≤ ε) (hT : 0 ≤ T)

include hL he hG hT in
example (u : UniformDephasing d κ F M) (hm : m ∈ F) (hi : ∀ a ∈ s, ¬ P a i) :
    let D := observableDual (familyGen m.J m.h m.β κ ε P G s)
    EntryFlow.flow D T (spinAd i true O - O) =
      spinAd i true (EntryFlow.flow D T O) - EntryFlow.flow D T O ∧
    fullZ i (EntryFlow.flow D T O) ≤ Real.exp (-(commonRate κ M)*T) * fullZ i O :=
  u.site m hm hL ε he P G hG s i hi T hT O

include hL he hG in
example (hm : deficit d m ≤ M) (t η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen m.J m.h m.β 0 ε P G s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), fullZ i Y - fullZ i (EntryFlow.flow D (t-r) O) ≤
      r * (‖spinDefect D i true Y‖ - commonRate 0 M * fullZ i Y + η) :=
  common_increment hm le_rfl ε P G s hL he hG i O t η hη

variable [Fintype A] (B : ℝ) (hB : 0 ≤ B) (hload : WeightBound P (perturbWeight P G) B)

include hL he hG hT hB hload in
example (u : UniformDephasing d κ F M) (hm : m ∈ F) :
    let D := observableDual (familyGen m.J m.h m.β κ ε P G Finset.univ)
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-(commonRate κ M)*T) * totalZ O +
      ε * B * taggedIntegral T (fun t => totalQ (EntryFlow.flow D t O)) :=
  (u.total m hm hL ε he P G hG B hB hload Finset.univ T hT O).original

include hL he hG hT hB hload in
example (u : UniformDephasing d 0 F M) (hm : m ∈ F) :
    let D := observableDual (familyGen m.J m.h m.β 0 ε P G s)
    let α := commonRate 0 M
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
      ε * B * taggedIntegral T (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O)) :=
  (u.total m hm hL ε he P G hG B hB hload s T hT O).weighted

end
end IsingStability.Stopped.Family48
