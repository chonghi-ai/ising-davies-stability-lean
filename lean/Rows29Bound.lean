import Rows29Sum

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L r : ℕ} {S : Finset (PhaseSite d)} {K : ℝ}

theorem row_large (hl : 3 ≤ L) (hr : 2*r+1 < L)
    (hs : S ⊆ cube d r) (h0 : 0 ∈ S) (hK : 0 ≤ K) (a : TorusSite d L) :
    (1 - phi S K) * row K a ≤ S.card := by
  have hu := row_cut hl hK (S.image (place r hl)) (place r hl 0)
    (Finset.mem_image_of_mem _ h0)
  rw [price_place hl hr hs h0 K,Finset.card_image_of_injOn ((place_inj d hl hr.le).mono hs),
    row,pair_shift K _ a] at hu
  exact hu

theorem row_small (hr : L ≤ 2*r+1) (hK : 0 ≤ K) (S : Finset (PhaseSite d))
    (a : TorusSite d L) : (1 - phi S K) * row K a ≤ (↑(2*r+1 : ℕ) : ℝ)^d := by
  have hu : 1 - phi S K ≤ 1 := sub_le_self _ (phi_nonneg hK S)
  exact (mul_le_of_le_one_left (row_nn hK a) hu).trans ((row_top K a).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) d))

theorem row_all (hl : 3 ≤ L) (hs : S ⊆ cube d r) (h0 : 0 ∈ S) (hK : 0 ≤ K)
    (a : TorusSite d L) : (1 - phi S K) * row K a ≤ (↑(2*r+1 : ℕ) : ℝ)^d := by
  rcases le_or_gt L (2*r+1) with h|h
  · exact row_small h hK S a
  apply (row_large hl h hs h0 hK a).trans
  have hh := Finset.card_le_card hs
  rw [cube,grid_card] at hh
  exact_mod_cast hh

theorem chi_row (hl : 3 ≤ L) (J β : ℝ) (a : TorusSite d L) :
    chi d L J β = row (β*J) a := by
  rw [chi,div_eq_iff (volume_pos hl d).ne',volume_card,mul_comm]
  change second J β (Finset.univ : Finset (TorusSite d L)) = _
  rw [second_eq]
  have he (x : TorusSite d L) : (∑ j, Susc.corr J β x j) = row (β*J) a := by
    simp_rw [← periodic_pair]
    exact pair_shift _ _ _
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem chi_all (hl : 3 ≤ L) (hs : S ⊆ cube d r) (h0 : 0 ∈ S) {J β : ℝ} (hK : 0 ≤ β*J) :
    (1 - phi S (β*J)) * chi d L J β ≤ (↑(2*r+1 : ℕ) : ℝ)^d := by
  rw [chi_row hl J β (place r hl 0)]
  exact row_all hl hs h0 hK _

end
end IsingStability.Stopped.Susc.Free.SL
