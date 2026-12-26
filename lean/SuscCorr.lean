import SuscGrid

/-! # A static comparison with a nonsummable correlation profile is enough -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


variable {d L : ℕ} {J β : ℝ}

/-- The torus and the injection may depend on the requested sites and precision. -/
def Dominates (d : ℕ) (J β : ℝ) (G : PhaseSite d → ℝ) :=
  ∀ B : Finset (PhaseSite d), ∀ δ : ℝ, 0 < δ →
    ∃ L : ℕ, 3 ≤ L ∧ ∃ e : PhaseSite d → TorusSite d L, Set.InjOn e B ∧
      ∀ x ∈ B, ∀ y ∈ B, G (y-x) ≤ corr J β (e x) (e y) + δ

def StaticInput (d : ℕ) (J β : ℝ) :=
  ∃ G : PhaseSite d → ℝ, (∀ z, 0 ≤ G z) ∧ ¬Summable G ∧ Dominates d J β G

theorem transfer (G : PhaseSite d → ℝ) (B : Finset (PhaseSite d)) (δ : ℝ)
    (e : PhaseSite d → TorusSite d L) (he : Set.InjOn e B)
    (hc : ∀ x ∈ B, ∀ y ∈ B, G (y-x) ≤ corr J β (e x) (e y) + δ) :
    pairSum G B ≤ second J β (B.image e) + (B.card : ℝ) * (B.card * δ) := by
  rw [second_eq,Finset.sum_image he]
  simp_rw [Finset.sum_image he]
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, (corr J β (e x) (e y) + δ) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hc x hx y hy
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

theorem static_blocks (hs : StaticInput d J β) : BlockDiverges d J β := by
  obtain ⟨G,hn,hd,hc⟩ := hs
  intro C hC
  obtain ⟨s,hs⟩ : ∃ s : Finset (PhaseSite d), (C+1) * 3^d < ∑ z ∈ s, G z := by
    by_contra! h
    exact hd (summable_of_sum_le hn h)
  obtain ⟨A,B,ha,hb,hab,ht⟩ := grid_cover s
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast ha
  have hq : 0 < (B.card : ℝ) := lt_of_lt_of_le hp (by exact_mod_cast Finset.card_le_card hab)
  obtain ⟨L,hl,e,he,hh⟩ := hc B _ (inv_pos.mpr hq)
  refine ⟨L,hl,B.image e,?_⟩
  have h₁ := (mul_lt_mul_of_pos_left hs hp).trans_le (pair_lower G hn s A B hab ht)
  have h₂ := transfer G B _ e he hh
  rw [mul_inv_cancel₀ hq.ne',mul_one] at h₂
  rw [Finset.card_image_of_injOn he]
  have heq : (B.card:ℝ) = 3^d * (A.card:ℝ) := by rw [hb]; push_cast; rfl
  rw [heq] at h₂ ⊢
  linarith

theorem static_gap (hs : StaticInput d J β) : ArbitrarilySmallGap d (β*J) :=
  small_gap (static_blocks hs)

theorem lattice_from_order (hd : 0 < d) (G : PhaseSite d → ℝ) (hc : Dominates d J β G)
    {m : ℝ} (hm : 0 < m) (hg : ∀ z, m^2 ≤ G z) : StaticInput d J β := by
  refine ⟨G,fun z => (sq_nonneg m).trans (hg z),?_,hc⟩
  have hi : Infinite (PhaseSite d) :=
    Infinite.of_injective (fun z : ℤ => fun _ : Fin d => z)
      (fun _ _ he => congrFun he ⟨0,hd⟩)
  intro h
  exact hi.not_finite (Finite.of_summable_const (pow_pos hm 2)
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg m) hg h))

end Susc
end
end IsingStability.Stopped


