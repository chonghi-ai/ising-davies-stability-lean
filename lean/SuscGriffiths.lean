import SuscBlock

/-! # Finite Griffiths inequalities via signs and the relative spin field -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


variable {V : Type} [Fintype V] {f g H : Spin V → ℝ}

def turn (z : Spin V) : Spin V ≃ Spin V where
  toFun x i := if z i then x i else !(x i)
  invFun x i := if z i then x i else !(x i)
  left_inv x := by funext i; cases h : z i <;> simp [h]
  right_inv x := by funext i; cases h : z i <;> simp [h]

def Sign (f : Spin V → ℝ) := (∀ x, f x = 1 ∨ f x = -1) ∧
  ∀ z x, f (turn z x) = f z * f x

omit [Fintype V] in
theorem sign_at (i : V) : Sign (fun x => spinSign (x i)) := by
  constructor
  · intro x
    cases h : x i <;> simp [spinSign,h]
  intro z x
  cases h : z i <;> cases k : x i <;> norm_num [turn,h,k,spinSign]

omit [Fintype V] in
theorem Sign.mul (hf : Sign f) (hg : Sign g) : Sign (fun x => f x * g x) := by
  constructor
  · intro x
    rcases hf.1 x with h|h <;> rcases hg.1 x with k|k <;> norm_num [h,k]
  intro z x
  simp only [hf.2,hg.2]
  ring

variable [DecidableEq V]

def Positive (H : Spin V → ℝ) := ∀ f, Sign f → 0 ≤ ∑ x, f x * Real.exp (H x)

theorem positive_zero : Positive (fun _ : Spin V => 0) := by
  intro f hf
  simp only [Real.exp_zero,mul_one]
  by_cases h : ∃ z, f z = -1
  · obtain ⟨z,hz⟩ := h
    have he := Equiv.sum_comp (turn z) f
    simp only [hf.2,hz,neg_one_mul,Finset.sum_neg_distrib] at he
    linarith
  exact Finset.sum_nonneg fun x _ => le_of_lt (by
    rw [(hf.1 x).resolve_right (fun hx => h ⟨x,hx⟩)]
    exact zero_lt_one)

def Ferro (H : Spin V → ℝ) := ∀ K, Positive K → Positive (fun x => K x + H x)

theorem ferro_term (hf : Sign f) {a : ℝ} (ha : 0 ≤ a) :
    Ferro (fun x => a * f x) := by
  intro K hK g hg
  let c := (Real.exp a + Real.exp (-a))/2
  let s := (Real.exp a - Real.exp (-a))/2
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  calc
    0 ≤ c * ∑ x, g x * Real.exp (K x) + s * ∑ x, (g x * f x) * Real.exp (K x) :=
      add_nonneg (mul_nonneg hc (hK _ hg)) (mul_nonneg hs (hK _ (hg.mul hf)))
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold c s
      simp only [Real.exp_add]
      rcases hf.1 x with hx|hx
      · simp only [hx,mul_one]
        ring
      · simp only [hx,mul_neg_one]
        ring

def Twin (H : Spin V → ℝ) :=
  ∀ z, Ferro (fun x => H x + H (turn z x))

theorem twin_term (hf : Sign f) {a : ℝ} (ha : 0 ≤ a) :
    Twin (fun x => a * f x) := by
  intro z
  have hz : 0 ≤ 1+f z := by rcases hf.1 z with h|h <;> norm_num [h]
  refine Eq.mpr (congrArg Ferro ?_) (ferro_term hf (mul_nonneg ha hz))
  funext x
  simp only [hf.2]
  ring

theorem twin_sum {I : Type} (s : Finset I) (k : I → Spin V → ℝ)
    (h : ∀ i ∈ s, Twin (k i)) : Twin (fun x => ∑ i ∈ s, k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro z K hK
    simpa using hK
  | @insert i s hi ih =>
    intro z K hK
    have ht := h i (Finset.mem_insert_self i s) z
    have hu := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) z K hK
    refine Eq.mpr (congrArg Positive ?_) (ht _ hu)
    funext x
    simp only [Finset.sum_insert hi]
    ring

theorem positive_half (hh : Twin (fun x => H x / 2)) : Positive H := by
  have he := hh (fun _ => true) _ positive_zero
  refine Eq.mpr (congrArg Positive ?_) he
  funext x
  simp only [show turn (fun _ : V => true) x = x by funext i; simp [turn]]
  ring

end Susc
end
end IsingStability.Stopped



