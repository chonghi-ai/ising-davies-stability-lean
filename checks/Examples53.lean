import Finite53

/-! Applications to limit parameters and physical models. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
open Susc.Free.SL Filter Topology
noncomputable section
variable {F : Set Model} {d R b : ℕ} {k h κ M B : ℝ}

example (d : ℕ) (F : Set Model) : IsCompact (tableClosure53 d F) :=
  tableClosure53_compact d F

example (d : ℕ) : tableClosure53 d ∅ = ∅ := by
  simp [tableClosure53,imageKH]

example (h : ℝ) (j : Fin (2*d+1)) :
    table53 d 0 h j = isingProb 1 h := by simp [table53]

example (m : Model) (he : deficit d m = M) :
    table53 d (K m) (H m) 0 = resetFloor M := by rw [table53_first,he]

example (u : UniformDephasing d κ F M) (p : Table53 d) (hp : p ∈ tableClosure53 d F)
    (j : Fin (2*d+1)) : 0 < p j :=
  (u.positiveFloor.trans_le (tableClosure53_floor u p hp)).trans_le
    (tableClosure53_mono hp (Fin.zero_le j))

example (b d : ℕ) (hb : 3 ≤ b) (t : ℝ) :
    ContinuousAt (tableGap53 d b hb t) (fun _ => 1) :=
  (tableGap53_continuous d b hb t).continuousAt

example (d R : ℕ) (κ M t : ℝ) :
    IsOpen {p | tableTest53 d R κ M t p < 1/4} := tableTest53_open d R κ M t

example (m : Model) (t : ℝ) :
    tableTest53 d R κ M t (table53 d (m.β*m.J) (m.β*|m.h|)) =
      familyTest52 d R κ M t m := tableTest53_actual d R κ M t m

example (p : Table53 d) (T : ℕ) (he : tableTest53 d R κ M T p = 1/4) :
    p ∉ {q | tableTest53 d R κ M T q < 1/4} := not_lt.mpr he.ge

example (hd : 0 < d) (hκ : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F)
    (hB : 0 < B) (hz : (k,(0:ℝ)) ∈ closure (imageKH F)) :
    ENNReal.ofReal k < criticalBeta d 1 ∧
    ∃ T : ℕ, 1 ≤ T ∧
      tableTest53 d (originalSlope d κ B * T) κ M T (table53 d k 0) < 1/4 :=
  ⟨ha.1 k hz,finite_strict53 hd hκ M B hB ha.1 hz⟩

example (ha : Region d (criticalBeta d 1) F)
    (he : ENNReal.ofReal k = criticalBeta d 1) :
    (k,(0:ℝ)) ∉ closure (imageKH F) :=
  fun hz => (ha.1 k hz).ne he

example (ha : Region d (criticalBeta d 1) F) (hd : 0 < d)
    (hk : 0 < k) (hz : (k,h) ∈ closure (imageKH F)) :
    GapRelaxation (uInfinity d 1 (h/k) k) := positive_gap53 hd ha.1 hz hk

example : criticalBeta 1 1 = ⊤ := critical_chain zero_le_one

example (hF : Bounded 1 F) (hz : (k,h) ∈ closure (imageKH F)) (hB : 0 < B) :
    ∃ T : ℕ, 1 ≤ T ∧ tableTest53 1 (originalSlope 1 0 B * T) 0 M T (table53 1 k h) < 1/4 :=
  finite_strict53 one_pos le_rfl M B hB ((line_region_iff_bounded F).mpr hF).1 hz

example (hb : 3 ≤ b) (h t : ℝ) :
    uTorus d b hb 0 h 1 t = Real.exp (-t) := uTorus_zero53 d b hb h t

example (hd : 0 < d) (hB : 0 < B) :
    ∃ T : ℕ, 1 ≤ T ∧ tableTest53 d (originalSlope d 0 B * T) 0 M T (table53 d 0 1) < 1/4 := by
  obtain ⟨T,ht,hpass⟩ := strict_zero53 hd le_rfl M B hB 1
  refine ⟨T,ht,?_⟩
  rw [tableTest53_zero]
  exact hpass

example (hd : 0 < d) (hκ : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F) :
    ∃ M : ℝ, (∀ a ∈ F, deficit d a ≤ M) ∧
      ∀ B : ℝ, 0 < B → ∀ a ∈ F, ∃ T : ℕ, 1 ≤ T ∧
        familyTest52 d (originalSlope d κ B * T) κ M T a < 1/4 := by
  obtain ⟨M,u,_,_,hall⟩ := finite_family53 hd hκ ha
  refine ⟨M,u.bound,?_⟩
  intro B hB a haF
  have hz : (K a,H a) ∈ closure (imageKH F) := subset_closure ⟨a,haF,rfl⟩
  obtain ⟨T,ht,hpass⟩ := (hall B hB _ _ hz).2
  rw [tableTest53_actual] at hpass
  exact ⟨T,ht,hpass⟩

example (hd : 0 < d) (hκ : 0 ≤ κ) (ha : Region d (criticalBeta d 1) F)
    (hB : 0 < B) (a : ℕ → Model) (haF : ∀ n, a n ∈ F)
    (hz : Tendsto (fun n => (K (a n),H (a n))) atTop (𝓝 (k,h))) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ᶠ n in atTop,
      familyTest52 d (originalSlope d κ B * T) κ M T (a n) < 1/4 := by
  have hp : Tendsto (fun n => table53 d (K (a n)) (H (a n))) atTop (𝓝 (table53 d k h)) :=
    by simpa only [Function.comp_def] using ((table53_continuous d).tendsto (k,h)).comp hz
  obtain ⟨T,ht,_,hev⟩ := (finite_sequence53 hd hκ M B hB ha a haF hz hp).2
  exact ⟨T,ht,hev⟩

end
end IsingStability.Stopped.Family48
