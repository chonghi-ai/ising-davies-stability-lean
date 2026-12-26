import Rows29Cut

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L : ℕ} {K : ℝ} (hl : 3 ≤ L)

def row (K : ℝ) (a : TorusSite d L) := ∑ b, pair K (periodic d L) a b

def price (A : Finset (TorusSite d L)) (K : ℝ) (a : TorusSite d L) :=
  Real.tanh K * ∑ e ∈ exits A, pair K (withinEdges A) a e.1

theorem row_top (K : ℝ) (a : TorusSite d L) : row K a ≤ (L:ℝ)^d := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun b _ => pair_le_one K (periodic d L) a b)
  simpa only [row,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,torusSite_card,
    Nat.cast_pow,mul_one] using ht

theorem row_nn (hK : 0 ≤ K) (a : TorusSite d L) : 0 ≤ row K a :=
  Finset.sum_nonneg fun _ _ => pair_nonneg hK _ _ _

include hl
theorem row_cut (hK : 0 ≤ K) (A : Finset (TorusSite d L)) (a : TorusSite d L) (ha : a ∈ A) :
    (1 - price A K a) * row K a ≤ A.card := by
  let F (e : TorusSite d L × TorusSite d L) := Real.tanh K * pair K (withinEdges A) a e.1
  have hb (b : TorusSite d L) :
      pair K (periodic d L) a b ≤ (if b ∈ A then 1 else 0) +
        ∑ e ∈ exits A, F e * pair K (periodic d L) e.2 b := by
    by_cases hi : b ∈ A
    · rw [ite_eq_left hi]
      exact (pair_le_one _ _ _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg
        fun _ _ => mul_nonneg (mul_nonneg (tanh_bounds hK).1 (pair_nonneg hK _ _ _))
          (pair_nonneg hK _ _ _)))
    rw [ite_eq_right hi,zero_add]
    exact torus_cut hl hK A a b ha hi

  have he := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb b)
  rw [Finset.sum_add_distrib,← Finset.sum_filter, Finset.sum_const,
    show Finset.univ.filter (fun b => b ∈ A) = A by ext; simp,
    nsmul_eq_mul,mul_one,Finset.sum_comm] at he
  have hu (e : TorusSite d L × TorusSite d L) :
      ∑ b, F e * pair K (periodic d L) e.2 b = F e * row K a := by
    rw [← Finset.mul_sum,pair_shift K e.2 a]
    rfl
  simp_rw [hu] at he
  rw [← Finset.sum_mul] at he
  have hF : ∑ e ∈ exits A, F e = price A K a := (Finset.mul_sum _ _ _).symm
  rw [hF] at he
  rw [sub_mul,one_mul,sub_le_iff_le_add]
  exact he

theorem price_place {r : ℕ} (hr : 2*r+1 < L) {S : Finset (PhaseSite d)}
    (hs : S ⊆ cube d r) (h0 : 0 ∈ S) (K : ℝ) :
    price (S.image (place r hl)) K (place r hl 0) = phi S K := by
  unfold price phi
  rw [sum_exits _ (fun z => pair K (withinEdges _) (place r hl 0) z),
    Finset.sum_image ((place_inj d hl hr.le).mono hs)]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [torusNbr_image hl,Finset.sum_image (torusMove_inj hl _).injOn]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [step_mem hl hr hs hz,within_pair hl hr hs K h0 hz])

end
end IsingStability.Stopped.Susc.Free.SL
