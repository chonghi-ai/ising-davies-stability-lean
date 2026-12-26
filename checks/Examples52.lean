import Criterion52

/-! Independent consumers. No supplemental declarations. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
variable {d L L₀ R b T : ℕ} {F : Set Model} {M κ B : ℝ} {m : Model}

example (h : deficit d m = M) : resetFloor (deficit d m) = resetFloor M :=
  congrArg resetFloor h

example (M : ℝ) : 0 < 2 * (0 : ℝ) + (1 + Real.exp (2 * M))⁻¹ / 2 :=
  commonRate_pos le_rfl M

example (h : 0 ≤ m.h) : sectorRate d m false = resetFloor (deficit d m) := by
  simp [sectorRate, deficit, H, abs_of_nonneg h, spinSign, sub_eq_add_neg]

example (h : m.h ≤ 0) : sectorRate d m true = resetFloor (deficit d m) := by
  simp [sectorRate, deficit, H, abs_of_nonpos h, spinSign, sub_eq_add_neg]

example (hb : m.β = 0) (b : Bool) : sectorRate d m b = 1/2 := by
  norm_num [sectorRate, resetFloor, K, hb]

example (hL : 3 ≤ L) (t : ℝ) (hn : m.h ≤ 0) :
    uTorus d L hL m.J (-m.h) m.β t = uTorus d L hL m.J m.h m.β t := by
  simpa only [abs_of_nonpos hn] using uTorus_abs52 d L hL m.J m.h m.β t

example (hL : 3 ≤ L) (hu : deficit d m = M) :
    ∃ z : Spin (TorusSite d L), ∀ x,
    (resetFloor M / Real.exp 1)^(L^d) ≤ classicalKernel m.J m.h m.β 1 x z :=
  small_atom hL le_rfl hu.le

example (hL : 3 ≤ L) (hs : L < L₀) (u : UniformDephasing d 0 F M)
    (hm : m ∈ F) (t : ℝ) (ht : 0 ≤ t) :
    gibbsDistance d L m.J m.h m.β 0 t ≤
      ((L₀^d : ℕ) : ℝ) * Real.exp (-commonRate 0 M*t) +
      2 * (1 - (resetFloor M / Real.exp 1) ^ (L₀^d)) ^ ⌊t⌋₊ :=
  small_distance52 le_rfl u hm hL hs.le t ht

example (hL : 3 ≤ L) (hk : 0 ≤ κ) (hm : m ∈ F) (u : UniformDephasing d κ F M) :
    gibbsDistance d L m.J m.h m.β κ 0 ≤ ((L^d : ℕ) : ℝ) + 2 := by
  simpa [smallEnvelope52] using small_distance52 hk u hm hL le_rfl 0 le_rfl

example (hk : 0 ≤ κ) (u : UniformDephasing d κ F M) (hB : 0 < B) :
    ∃ t : ℝ, 0 < t ∧ smallEnvelope52 d 3 κ M t ≤ 1/4 ∧
      0 < 1 / (4 * t * ((3^d : ℕ) : ℝ) * B) := by
  obtain ⟨t,ht,hq,he,_⟩ := small_family52 hk u 3 (by decide) B hB
  exact ⟨t,ht,hq,he⟩

example (hk : 0 ≤ κ) (u : UniformDephasing d κ F M) (hB : 0 < B)
    (hp : 0 < L₀) :
    ∃ t : ℝ, 0 < t ∧ ∀ n ∈ F, ∀ l : ℕ, 3 ≤ l → l < L₀ →
      AllPerturbations d l n.J n.h n.β κ (1 / (4 * t * ((L₀^d : ℕ) : ℝ) * B)) B 4
        (Real.log 2 / t) := by
  obtain ⟨t,ht,_,he,_,hmix⟩ := small_family52 hk u L₀ hp B hB
  exact ⟨t,ht,fun n hn l hl hs => hmix n hn l hl hs _ he.le le_rfl⟩

example (h : familyTest52 d R κ M T m = 1/4) :
    ¬ familyTest52 d R κ M T m < 1/4 := not_lt.mpr h.ge

example (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M) (hm : m ∈ F)
    (hB : 0 < B) (hT : 1 ≤ T) (hr : R = originalSlope d κ B * T)
    (h : familyTest52 d R κ M T m = 1/4) :
    SizeEstimate d (2*R+3) m.J m.h m.β κ B (originalThreshold d R κ B T)
      (Real.log 2 / (T:ℝ)) := by
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  exact common_criterion52 u hm hk hd R (b := 2*R+3) le_rfl B hB T ht
    (by exact_mod_cast hr) h.le _ le_rfl _
    (original_threshold_pos d R κ B T hk hB (zero_lt_one.trans_le ht)).le le_rfl

example (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M) (hm : m ∈ F)
    (hB : 0 < B) (hT : 1 ≤ T) (hr : R = originalSlope d κ B * T)
    (hl : 2*R+3 ≤ L) (h : familyTest52 d R κ M T m < 1/4) :
    AllPerturbations d L m.J m.h m.β κ 0 B
      (8 * Real.exp (propRate d κ B * T) * ((L^d : ℕ) : ℝ)) (Real.log 2 / (T:ℝ)) :=
  large_printed52 hd hk u B hB T hT R hr hm h hl 0 le_rfl
    (large_family52 hd hk u B hB T hT R hr).1.le

example (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M) (hB : 0 < B)
    (hT : 1 ≤ T) (hr : R = originalSlope d κ B * T) (hb : 2*R+3 ≤ b) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ n ∈ F,
      comparisonTest52 d R b (by omega) κ M T n ≤ 1/4 →
      ∀ l : ℕ, 3 ≤ l → SizeEstimate d l n.J n.h n.β κ B ε₀ c := by
  obtain ⟨ε₀,c,he,hc,hp⟩ := criterion_side52 hd hk u B hB T hT R hr b hb
  exact ⟨ε₀,c,he,hc,fun n hn hs l hl => hp n hn hs l hl ε₀ he.le le_rfl⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Bounded d F) :
    ∃ M : ℝ, (∀ n ∈ F, deficit d n ≤ M) ∧ ∀ B : ℝ, 0 < B → ∀ T : ℕ, 1 ≤ T →
      ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ n ∈ F,
        familyTest52 d (originalSlope d κ B * T) κ M T n < 1/4 →
        ∀ l : ℕ, 3 ≤ l → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
          AllPerturbations d l n.J n.h n.β κ ε B (8 * ((l^d : ℕ) : ℝ)) c := by
  obtain ⟨M,u,hp⟩ := from_bounded52 hd hk h
  exact ⟨M,u.bound,hp⟩

end
end IsingStability.Stopped.Family48
