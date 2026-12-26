import ClockSuffixExposure

/-! # Total variation controlled by ambiguity of a shared marginal -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B X : Type}
def massVariation (q w : A → ℝ) : ℝ :=
  (∑' z, |q z - w z|) / 2

theorem massVariation_nonneg (q w : A → ℝ) : 0 ≤ massVariation q w :=
  div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem massVariation_zero {q w : A → ℝ} (hq : Summable (q))
    (hw : Summable (w)) :
    massVariation q w = 0 ↔ q = w := by
  constructor
  · intro he
    funext z
    have hz := le_hasSum (hq.sub hw).abs.hasSum (z : A)
      (fun _ _ => abs_nonneg _)
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply hz.trans
    unfold massVariation at he
    exact (div_eq_zero_iff.mp he).resolve_right (by norm_num) |>.le
  · rintro rfl
    simp [massVariation]

theorem massTest_sum {q : A → ℝ} (hq : Summable (q))
    (hn : ∀ z, 0 ≤ q z) (F : A → ℝ)
    (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun z => q z * F z) :=
  Summable.of_nonneg_of_le (fun z => mul_nonneg (hn _) (hF z).1)
    (fun z => mul_le_of_le_one_right (hn _) (hF z).2) hq

theorem massVariation_test {q w : A → ℝ} (hq : HasSum (q) 1)
    (hw : HasSum (w) 1)
    (hn : ∀ z, 0 ≤ q z) (ho : ∀ z, 0 ≤ w z)
    (C : ℝ) (h : ∀ F : A → ℝ, (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      (∑' z, q z * F z) - (∑' z, w z * F z) ≤ C) :
    massVariation q w ≤ C := by
  let a := q
  let b := w
  let F (z : A) : ℝ := if b z ≤ a z then 1 else 0
  have hF (z) : F z ∈ Set.Icc (0:ℝ) 1 := by unfold F; split <;> simp
  have hs := ((massTest_sum hq.summable hn F hF).hasSum.sub
    (massTest_sum hw.summable ho F hF).hasSum).mul_left 2
  have he := hs.sub (hq.sub hw)
  have ha : HasSum (fun z => |a z - b z|) (2 * ((∑' z, a z * F z) -
      (∑' z, b z * F z)) - (1-1)) := by
    apply he.congr_fun
    intro z
    symm
    change 2 * (a z * F z - b z * F z) - (a z - b z) = _
    unfold F
    split
    · rename_i hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      ring
    · rename_i hz
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))]
      ring
  unfold massVariation
  rw [ha.tsum_eq]
  change (2 * ((∑' z, q z * F z) -
    (∑' z, w z * F z)) - (1-1)) / 2 ≤ C
  linarith only [h F hF]

theorem pushMass_nonneg (f : A → B) {v : A → ℝ} (h : 0 ≤ v) :
    0 ≤ pushMass f v := fun _ => tsum_nonneg (fun z => h z.val)

theorem massTest_push (f : A → B) {u : A → ℝ} (hu : HasSum u 1) (hn : 0 ≤ u)
    (F : B → ℝ) (hF : ∀ b, F b ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun a => u a * F (f a)) (∑' b, pushMass f u b * F b) := by
  have h := (massTest_sum hu.summable hn (F ∘ f) (fun _ => hF _)).hasSum
  rw [(pushMass_test f u hu.summable F h).tsum_eq]
  exact h

theorem massVariation_ambiguity (f : A → X) (g : A → B) (h : X → B)
    (bad : X → Prop) {u v : A → ℝ} (hu : HasSum u 1) (hv : HasSum v 1)
    (hn : 0 ≤ u) (ho : 0 ≤ v) (he : pushMass f u = pushMass f v)
    (hf : ∀ a, (0 < u a ∨ 0 < v a) → ¬bad (f a) → g a = h (f a)) :
    massVariation (pushMass g u) (pushMass g v) ≤
      ∑' x, pushMass f u x * eventFlag (bad x) := by
  classical
  apply massVariation_test (pushMass_one g hu) (pushMass_one g hv)
    (pushMass_nonneg g hn) (pushMass_nonneg g ho)
  intro F hF
  let G (x : X) := if bad x then (0:ℝ) else F (h x)
  have hG (x) : G x ∈ Set.Icc (0:ℝ) 1 := by unfold G; split; simp; exact hF _
  have h1 := massTest_push f hu hn G hG
  have h2 := massTest_push f hv ho G hG
  rw [← he] at h2
  have h3 := massTest_push f hu hn (fun x => eventFlag (bad x))
    (fun _ => by unfold eventFlag; split <;> simp)
  apply sub_le_iff_le_add.mpr
  refine le_trans (hasSum_le ?_ (massTest_push g hu hn F hF) (h3.add h1))
    (add_le_add_right (hasSum_le ?_ h2 (massTest_push g hv ho F hF)) _)
  · intro a
    by_cases hb : bad (f a)
    · simpa [G,hb,eventFlag] using mul_le_of_le_one_right (hn a) (hF (g a)).2
    rcases (hn a).eq_or_lt with he' | ha
    · simp [← he']
    simp [hf a (.inl ha) hb,G,hb,eventFlag]
  intro a
  by_cases hb : bad (f a)
  · simpa [G,hb] using mul_nonneg (ho a) (hF (g a)).1
  rcases (ho a).eq_or_lt with he' | ha
  · simp [← he']
  simp [hf a (.inr ha) hb,G,hb]

end
end IsingStability.Stopped

