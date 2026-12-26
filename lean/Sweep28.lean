import Sweep28List

/-! # The positive operator made out of two passes and its affine rescaling -/
set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section
variable {d L : ℕ} (hd : 1 ≤ d) (hl : 3 ≤ L) (J β : ℝ)

theorem B_add (l : List (TorusSite d L)) (f g : Obs d L) :
    B J β l (f+g) = B J β l f + B J β l g := by
  simp only [B, sweep_add]

theorem B_sub (l : List (TorusSite d L)) (f g : Obs d L) :
    B J β l (f-g) = B J β l f - B J β l g := by
  simp only [B, sweep_sub]

theorem B_smul (l : List (TorusSite d L)) (a : ℝ) (f : Obs d L) :
    B J β l (a • f) = a • B J β l f := by
  simp only [B, sweep_smul]

theorem C_add (l : List (TorusSite d L)) (f g : Obs d L) :
    C J β l (f+g) = C J β l f + C J β l g := by
  simp only [C, B_add, smul_add]
  abel

theorem C_sub (l : List (TorusSite d L)) (f g : Obs d L) :
    C J β l (f-g) = C J β l f - C J β l g := by
  simp only [C, B_sub, smul_sub]
  abel

theorem C_smul (l : List (TorusSite d L)) (a : ℝ) (f : Obs d L) :
    C J β l (a • f) = a • C J β l f := by
  simp only [C, B_smul, smul_sub]
  rw [smul_comm]

include hl

theorem B_pair (l : List (TorusSite d L)) (f g : Obs d L) :
    ip J β f (B J β l g) = ip J β (sweep J β l f) (sweep J β l g) :=
  (sweep_adj hl J β l f (sweep J β l g)).symm

theorem B_symm (l : List (TorusSite d L)) (f g : Obs d L) :
    ip J β (B J β l f) g = ip J β f (B J β l g) := by
  rw [ip_symm, B_pair hl, B_pair hl, ip_symm]

theorem B_positive (l : List (TorusSite d L)) (f : Obs d L) :
    0 ≤ ip J β f (B J β l f) := by
  rw [B_pair hl]
  exact ip_nonneg _ _ _

theorem B_centered {J β : ℝ} (l : List (TorusSite d L)) {f : Obs d L}
    (hf : Centered J β f) : Centered J β (B J β l f) :=
  sweep_centered hl l.reverse (sweep_centered hl l hf)

theorem C_symm (l : List (TorusSite d L)) (f g : Obs d L) :
    ip J β (C J β l f) g = ip J β f (C J β l g) := by
  rw [C, C, ip_left_sub, ip_right_sub, ip_left_smul, ip_right_smul, B_symm hl]

theorem C_centered {J β : ℝ} (l : List (TorusSite d L)) {f : Obs d L}
    (hf : Centered J β f) : Centered J β (C J β l f) :=
  centered_sub (centered_smul _ (B_centered hl l hf)) hf

theorem C_form (l : List (TorusSite d L)) (f : Obs d L) :
    ip J β (C J β l f) (C J β l f) = ip J β f f +
      (2/rho d L J β)^2 * (ip J β (B J β l f) (B J β l f) -
        rho d L J β * ip J β f (B J β l f)) := by
  have h := rho_pos hl d J β
  simp only [C, ip_left_sub, ip_right_sub, ip_left_smul, ip_right_smul, ip_symm J β (B J β l f) f]
  field_simp
  ring

include hd

/-- Apply the same estimate to the reverse order on the centred output of the first pass. -/
theorem B_contraction {J β : ℝ} {l : List (TorusSite d L)} (hc : Complete l)
    {f : Obs d L} (hf : Centered J β f) :
    ip J β (B J β l f) (B J β l f) ≤ rho d L J β * ip J β f (B J β l f) := by
  rw [B_pair hl J β l f f]
  exact sweep_contraction hd hl (complete_reverse hc) (sweep_centered hl l hf)

theorem C_contraction {J β : ℝ} {l : List (TorusSite d L)} (hc : Complete l)
    {f : Obs d L} (hf : Centered J β f) :
    ip J β (C J β l f) (C J β l f) ≤ ip J β f f := by
  rw [C_form hl]
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (B_contraction hd hl hc hf)))

end
end IsingStability.Stopped.Susc.Rate
