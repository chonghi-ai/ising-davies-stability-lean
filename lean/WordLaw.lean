import FiniteWords

/-!
# The finite probability space in Lemma 4.6

Each toss has an independent midpoint mark and a site choice, including
the null update. Restricting an independent word to any prefix preserves
its law at the same time step.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

section Words
variable {Ω : Type} (w : Ω → ℝ)

theorem wordMass_nonneg (hw : ∀ x, 0 ≤ w x) {n : ℕ} (a : Fin n → Ω) :
    0 ≤ wordMass w a :=
  Finset.prod_nonneg fun i _ => hw (a i)

variable [Fintype Ω]

theorem wordMass_total (hw : ∑ x, w x = 1) (n : ℕ) :
    (∑ a : Fin n → Ω, wordMass w a) = 1 := by
  induction n with
  | zero => simp [wordMass]
  | succ n ih =>
    have h := word_sum_succ w n (fun _ => (1:ℝ))
    simp only [smul_eq_mul, mul_one, ih, hw] at h
    exact h

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

theorem word_sum_snoc (n : ℕ) (f : (Fin (n+1) → Ω) → Y) :
    (∑ a, wordMass w a • f a) =
      ∑ t : Ω, w t • (∑ b : Fin n → Ω, wordMass w b • f (Fin.snoc b t)) := by
  rw [← (Fin.snocEquiv (n := n) (fun _ => Ω)).sum_comp
    (fun a => wordMass w a • f a), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change wordMass w (Fin.snoc b t) • f (Fin.snoc b t) = _
  unfold wordMass
  rw [Fin.prod_univ_castSucc, mul_comm, mul_smul]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- An arbitrary test on the first k tosses has its k-step expectation. -/
theorem word_prefix_law (hw : ∑ x, w x = 1) {k n : ℕ} (h : k ≤ n)
    (f : (Fin k → Ω) → Y) :
    (∑ a : Fin n → Ω, wordMass w a • f (fun i => a (Fin.castLE h i))) =
      ∑ b : Fin k → Ω, wordMass w b • f b := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [word_sum_snoc]
    have he (t : Ω) (b : Fin n → Ω) :
        (fun i : Fin k => Fin.snoc (α := fun _ => Ω) b t (Fin.castLE (Nat.le_succ_of_le h) i)) =
        (fun i : Fin k => b (Fin.castLE h i)) := by
      funext i
      exact Fin.snoc_castSucc (α := fun _ => Ω) t b (Fin.castLE h i)
    simp only [he, ih, ← Finset.sum_smul, hw, one_smul]

end Words

variable (V : Type) [Fintype V] (s : Finset ℝ)
  (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)

include hs in
theorem tossMass_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hsize : (Fintype.card V:ℝ)*δ ≤ 1)
    (a : Toss V s) : 0 ≤ tossMass V s δ a := by
  refine mul_nonneg ?_ (Midpoint.mass_nonneg s (hs _ a.2.property).1)
  cases a.1 with
  | none => exact sub_nonneg.mpr hsize
  | some => exact hδ

include hs h1 in
theorem tossMass_site (δ : ℝ) (i : Option V) :
    (∑ x : ↥s, tossMass V s δ (i, x)) =
    (match i with | none => 1 - Fintype.card V * δ | some _ => δ) := by
  simp only [tossMass, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s (Midpoint.mass s), Midpoint.mass_total s hs h1, mul_one]
  cases i <;> rfl

include hs h1 in
theorem tossMass_total (δ : ℝ) : ∑ a, tossMass V s δ a = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [tossMass_site V s hs h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

include hs h1 in
theorem eventual_word_law (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ (Fintype.card V:ℝ) * (T/n) ≤ 1 ∧
      (∀ a : Fin n → Toss V s, 0 ≤ wordMass (tossMass V s (T/n)) a) ∧
      (∑ a : Fin n → Toss V s, wordMass (tossMass V s (T/n)) a) = 1 := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat T).const_mul (Fintype.card V:ℝ)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually_lt_const one_pos] with n hn h
  exact ⟨hn, h.le, wordMass_nonneg _ (tossMass_nonneg V s hs (by positivity) h.le),
    wordMass_total _ (tossMass_total V s hs h1 _) n⟩

end
end IsingStability.Stopped
