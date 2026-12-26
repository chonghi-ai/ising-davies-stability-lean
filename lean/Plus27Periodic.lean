import Plus27Charged
import HeatTranslation

/-! # Translating the entire free cube to each periodic centre -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d R L : ℕ} {J β K W : ℝ}

theorem charged_row (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W)
    (hl : 3 ≤ L) (hr : 2*R+1 ≤ L) (i : TorusSite d L) :
    1 + (R:ℝ)/W ≤ ∑ j, corr J β i j := by
  let a := place R hl (0 : PhaseSite d)
  let e := torusTranslation a i
  let g := e ∘ (place R hl : PhaseSite d → TorusSite d L)
  have hg : Set.InjOn g ↑(cube d R) :=
    fun _ hx _ hy hxy => place_inj d hl hr hx hy (e.injective hxy)
  have hn : ∀ x ∈ cube d R, ∀ y ∈ cube d R, ∀ k, phaseMove x k = y → g y ∈ torusNbr (g x) :=
    fun x hx y hy k hxy => (torusTranslation_nbr a i _ _).mp (place_adj hl hr x hx y hy k hxy)
  have hc (z : PhaseSite d) :
      finiteCorr K (cube d R) 0 z ≤ corr J β i (g z) := by
    have he := (finiteCorr_coupling hK hk (cube d R) 0 z).trans
      (to_periodic (hK.trans hk) _ _ _ g hg hn)
    rwa [show g 0 = i from torusTranslation_here a i] at he
  refine (shell_mass hK h R).trans ((Finset.sum_le_sum fun z _ => hc z).trans ?_)
  rw [← Finset.sum_image hg]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => ?_
  rw [← periodic_pair]
  exact pair_nonneg (hK.trans hk) _ _ _

theorem charged_chi (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W)
    (hl : 3 ≤ L) (hr : 2*R+1 ≤ L) :
    1 + (R:ℝ)/W ≤ chi d L J β := by
  rw [chi,le_div_iff₀ (volume_pos hl d),volume_card,mul_comm]
  change _ ≤ second J β (Finset.univ : Finset (TorusSite d L))
  rw [second_eq]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (Finset.univ : Finset (TorusSite d L)))
      fun i _ => charged_row hK hk h hl hr i)

end Susc.Free.SL
end
end IsingStability.Stopped
