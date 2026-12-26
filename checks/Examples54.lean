import Stability54

/-! Regression tests for the boundary rules, witnesses and endpoints. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open Susc.Free.SL

variable {d b : ℕ} {κ M B : ℝ} {F : Set Model} {p : Table53 d}

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Region d (criticalBeta d 1) F) :
    Stable d κ F := stable_of_region54 hd hk h

example (hd : 0 < d) (hk : 0 ≤ κ) :
    Stable d κ ∅ := by
  apply stable_of_region54 hd hk
  exact ⟨by simp [Avoids,imageKH], ⟨0,by simp⟩⟩

example (hF : Bounded 1 F) : Stable 1 0 F :=
  stable_of_region54 one_pos le_rfl ((line_region_iff_bounded F).mpr hF)

example (ha : Region d (criticalBeta d 1) F)
    (k : ℝ) (he : ENNReal.ofReal k = criticalBeta d 1) :
    (k,(0:ℝ)) ∉ closure (imageKH F) := fun hz => (ha.1 k hz).ne he

example (hd : 0 < d) (u : UniformDephasing d κ F M)
    (hp : p ∈ tableClosure53 d F) (j : Fin (2*d+1)) (hj : 1 ≤ j.val) (hlt : p j < 1) :
    ∃ k h : ℝ, (k,h) ∈ closure (imageKH F) ∧ p = table53 d k h := by
  by_contra hn
  exact hlt.ne ((saturated54 hd u hp hn).2 j hj)

example (hd : 0 < d) (u : UniformDephasing d κ F M)
    (hp : p ∈ tableClosure53 d F) (hn : ¬ ∃ k h : ℝ,
      (k,h) ∈ closure (imageKH F) ∧ p = table53 d k h) :
    0 < p 0 ∧ ∀ j : Fin (2*d+1), j ≠ 0 → p j = 1 := by
  obtain ⟨hf,hs⟩ := saturated54 hd u hp hn
  exact ⟨u.positiveFloor.trans_le hf,fun j hj => hs j (Nat.one_le_iff_ne_zero.mpr (fun h => hj (Fin.ext h)))⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F) :
    ∃ m : ℝ, ∀ H : ℝ, 0 < H → ∀ q ∈ tableClosure53 d F, ∃ T : ℕ,
      1 ≤ T ∧ tableTest53 d (originalSlope d κ H * T) κ m T q < 1/4 := by
  obtain ⟨m,_,_,hall⟩ := closed_tests54 hd hk ha
  exact ⟨m,hall⟩

example (t : ℝ) (ht : 0 ≤ t) (p : Table53 1) (h : p 0 = 1/2)
    (hs : ∀ j : Fin (2*1+1), 1 ≤ j.val → p j = 1) :
    tableGap53 1 3 le_rfl t p ≤ (3/2:ℝ) * Real.exp (-((1/2)/2)*t) :=
  saturated_gap54 one_pos le_rfl (by norm_num : (0:ℝ) ≤ 1/2) h.ge
    (h.le.trans (by norm_num)) hs t ht

example (hd : 0 < d) (hb : 3 ≤ b) (t : ℝ) (ht : 0 ≤ t) :
    tableGap53 d b hb t (fun _ => 1) ≤ (3/2:ℝ) * Real.exp (-(1/2)*t) :=
  saturated_gap54 hd hb zero_le_one le_rfl le_rfl (fun _ _ => rfl) t ht

example (hd : 0 < d) (hb : 3 ≤ b) (hf : resetFloor M = p 0) (hu : p 0 ≤ 1)
    (hs : ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1) :
    tableGap53 d b hb 0 p ≤ (3/2:ℝ) * Real.exp (-(resetFloor M/2)*0) :=
  saturated_gap54 hd hb (resetFloor_pos M).le hf.le hu hs 0 le_rfl

example (h : p 0 = 1/2) (hd : 0 < d) (s : ℕ)
    (hs : ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1) :
    ∃ T : ℕ, 1 ≤ T ∧ tableTest53 d (s*T) 0 0 T p < 1/4 := by
  apply saturated_strict54 hd le_rfl _ _ hs
  · rw [h]
    norm_num [resetFloor]
  · rw [h]
    norm_num

example (hd : 0 < d) (s : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ tableTest53 d (s*T) 0 0 T (fun _ => 1) < 1/4 :=
  saturated_strict54 hd le_rfl (by norm_num [resetFloor]) le_rfl (fun _ _ => rfl) s

example (hb : 3 ≤ b) (hs : ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1)
    (i j : TorusSite d b) (hj : j ∈ torusNbr i) (x : Spin (TorusSite d b))
    (h : x i = true) (h' : x j = true) :
    tableRule53 hb p i x = 1 ∧ tableRule53 hb p j x = 1 :=
  ⟨forced54 hs hb i j hj x h',forced54 hs hb j i ((torusNbr_symm i j).mp hj) x h⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F)
    (hB : 0 < B) :
    ∃ m : ℝ, ∃ S : Finset {T : ℕ // 1 ≤ T}, ∀ a ∈ F, ∃ t ∈ S,
      familyTest52 d (originalSlope d κ B * t.val) κ m t.val a < 1/4 := by
  obtain ⟨m,_,hc,hall⟩ := closed_tests54 hd hk ha
  exact ⟨m,finite_subcover54 B hc (hall B hB)⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (hB : 0 < B) (S : Finset {T : ℕ // 1 ≤ T}) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ t ∈ S, ∀ m ∈ F,
      familyTest52 d (originalSlope d κ B * t.val) κ M t.val m < 1/4 →
      ∀ L : ℕ, 3 ≤ L → SizeEstimate d L m.J m.h m.β κ B ε₀ c := by
  obtain ⟨e,c,he,hc,hpass⟩ := finite_threshold54 hd hk u B hB S
  exact ⟨e,c,he,hc,fun t ht m hm h L hL => hpass t ht m hm h L hL e he.le le_rfl⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F) (hB : 0 < B) :
    ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧ ∀ a ∈ F, ∀ L : ℕ, 3 ≤ L →
      AllPerturbations d L a.J a.h a.β κ ε₀ B (C * ((L^d : ℕ) : ℝ)) c := by
  obtain ⟨e,C,c,he,hC,hc,hall⟩ := stable_of_region54 hd hk ha B hB
  exact ⟨e,C,c,he,hC,hc,fun a ha' L hL => hall a ha' L hL e he.le le_rfl⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a ∈ F,
      AllPerturbations d 3 a.J a.h a.β κ 0 B (C * ((3^d : ℕ) : ℝ)) c := by
  obtain ⟨_,C,c,he,hC,hc,hall⟩ := stable_of_region54 hd hk ha B hB
  exact ⟨C,c,hC,hc,fun a ha' => hall a ha' 3 le_rfl 0 le_rfl he.le⟩

example (hB : 0 < B) (hF : Bounded 1 F) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ a ∈ F, ∀ L : ℕ, 3 ≤ L →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → SizeEstimate 1 L a.J a.h a.β 0 B ε c := by
  obtain ⟨m,u,hc,hall⟩ := closed_tests54 one_pos (le_refl (0:ℝ)) ((line_region_iff_bounded F).mpr hF)
  obtain ⟨S,hS⟩ := finite_subcover54 B hc (hall B hB)
  obtain ⟨e,c,he,hc',h⟩ := finite_threshold54 one_pos (le_refl (0:ℝ)) u B hB S
  refine ⟨e,c,he,hc',?_⟩
  intro a ha'
  obtain ⟨t,ht,hpass⟩ := hS a ha'
  exact h t ht a ha' hpass

end
end IsingStability.Stopped.Family48
