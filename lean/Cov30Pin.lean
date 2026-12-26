import Cov30Adjust

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

omit [Fintype V] [DecidableEq V] in
theorem addSpin_true (i : V) : addSpin J g i true = g + J i := by
  funext j
  simp [addSpin,spinSign]

omit [Fintype V] [DecidableEq V] in
theorem addSpin_false (i : V) : addSpin J g i false = g - J i := by
  funext j
  simp [addSpin,spinSign,sub_eq_add_neg]

theorem cond_inc {i o : V} (ho : o ∈ S) (hc : Compare J (S.erase i) (J i)) :
    cond J S g i false o ≤ cond J S g i true o := by
  by_cases he : o=i
  · simp [cond,he,spinSign]
  simp only [cond,he,↓reduceIte,addSpin_false,addSpin_true]
  exact compare_lower J _ g hc (Finset.mem_erase.mpr ⟨he,ho⟩)

theorem cond_compare {h : V → ℝ} {i o : V} (ho : o ∈ S)
    (hc : Compare J (S.erase i) (h+J i)) :
    0 ≤ cond J S (g+h) i true o + cond J S (-g+h) i true o ∧
    cond J S (g+h) i true o + cond J S (-g+h) i true o ≤ 2 * cond J S h i true o := by
  by_cases he : o=i
  · norm_num [cond,he,spinSign]
  simp only [cond,he,↓reduceIte,addSpin_true,add_assoc]
  exact hc g _ (Finset.mem_erase.mpr ⟨he,ho⟩)

theorem mag_zero (o : V) : mag J S 0 o = 0 := by
  have h := mag_neg J S 0 o
  rw [neg_zero] at h
  linarith

theorem compare_empty (h : V → ℝ) (he : ∀ i ∈ S, h i = 0) : Compare J S h := by
  intro f o _
  rw [mag_congr J S (f+h) (f := f) (fun i hi => by simp [he i hi]),
    mag_congr J S (-f+h) (f := -f) (fun i hi => by simp [he i hi]),
    mag_congr J S h (f := 0) he, mag_neg, mag_zero]
  simp

end
end IsingStability.Stopped.DSS
