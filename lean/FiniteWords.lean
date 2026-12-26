import StoppedDerivative
import MarkKernel

/-!
# Independent finite choices for Lemma 4.6

A word of length n has a site (possibly null) and a midpoint atom at every
time. The full product weight is used for both coupled evolutions.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev Toss (V : Type) (s : Finset ℝ) := Option V × ↥s

def tossMass (V : Type) [Fintype V] (s : Finset ℝ) (δ : ℝ) (a : Toss V s) : ℝ :=
  (match a.1 with
    | none => 1 - Fintype.card V * δ
    | some _ => δ) * Midpoint.mass s a.2.val

def wordMass {Ω : Type} (w : Ω → ℝ) {n : ℕ} (a : Fin n → Ω) : ℝ := ∏ i, w (a i)

theorem word_sum_succ {Ω Y : Type} [Fintype Ω] [AddCommGroup Y] [Module ℝ Y]
    (w : Ω → ℝ) (n : ℕ) (f : (Fin (n+1) → Ω) → Y) :
    (∑ a, wordMass w a • f a) =
      ∑ t : Ω, w t • (∑ b : Fin n → Ω, wordMass w b • f (Fin.cons t b)) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Ω)).sum_comp
    (fun a => wordMass w a • f a), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change wordMass w (Fin.cons t b) • f (Fin.cons t b) = _
  unfold wordMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_smul]

theorem toss_average (V : Type) [Fintype V] (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (δ : ℝ)
    {Y : Type} [AddCommGroup Y] [Module ℝ Y] (z : Y) (f : V → ℝ → Y) :
    (∑ a : Toss V s, tossMass V s δ a • (match a.1 with
      | none => z
      | some i => f i (Midpoint.mark s a.2.val))) =
      z + δ • ∑ i, ((∑ x ∈ s, Midpoint.mass s x • f i (Midpoint.mark s x)) - z) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [tossMass, mul_smul, ← Finset.smul_sum]
  have hz : ∑ x : ↥s, Midpoint.mass s x.val • z = z := by
    rw [Finset.sum_coe_sort s (fun x => Midpoint.mass s x • z), ← Finset.sum_smul,
      Midpoint.mass_total s hs h1, one_smul]
  have hf (i : V) : (∑ x : ↥s, Midpoint.mass s x.val • f i (Midpoint.mark s x.val)) =
      ∑ x ∈ s, Midpoint.mass s x • f i (Midpoint.mark s x) :=
    Finset.sum_coe_sort s (fun x => Midpoint.mass s x • f i (Midpoint.mark s x))
  simp only [hz, hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    sub_smul, one_smul, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [mul_comm (Fintype.card V : ℝ) δ]
  abel

end
end IsingStability.Stopped
