import Sharp29Defs
import Peierls28Ends
import EntropyDissipation

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL.FK

variable {V L : Type} [Fintype V] [DecidableEq V]
    (p q : L → V) {K K' : ℝ}

theorem corr_coupling (hK : 0 ≤ K) (hk : K ≤ K') (H : Finset L) (a b : V) :
    corr p q K H a b ≤ corr p q K' H a b := by
  have h := exponent_mono H (fun e => (sign_at (p e)).mul (sign_at (q e)))
    (fun _ => zero_le_one) hK hk ((sign_at a).mul (sign_at b))
  simpa only [mean,exponent,mul_one,corr,logWt] using h

theorem cost_coupling (hK : 0 ≤ K) (hk : K ≤ K') (H : Finset L) (a : V) (S : Finset V) :
    cost p q K H a S ≤ cost p q K' H a S := by
  unfold cost
  refine Finset.sum_le_sum fun e _ => add_le_add ?_ ?_
  · split
    · exact corr_coupling p q hK hk (inner p q H S) a (p e)
    · exact le_rfl
  · split
    · exact corr_coupling p q hK hk (inner p q H S) a (q e)
    · exact le_rfl

theorem sep_coupling (hK : 0 ≤ K) (hk : K ≤ K') {H : Finset L} {a b : V}
    (hs : sep p q K H a b) : sep p q K' H a b :=
  fun S ha hb => (hs S ha hb).trans (cost_coupling p q hK hk H a S)

theorem corr_continuous (H : Finset L) (a b : V) : Continuous (fun t => corr p q t H a b) := by
  unfold corr logWt
  apply Continuous.div
  · refine continuous_finsetSum _ fun _ _ => continuous_const.mul (Real.continuous_exp.comp ?_)
    exact continuous_finsetSum _ fun _ _ => continuous_id.mul continuous_const
  · refine continuous_finsetSum _ fun _ _ => Real.continuous_exp.comp ?_
    exact continuous_finsetSum _ fun _ _ => continuous_id.mul continuous_const
  intro x
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem integrated_sep (hK : 0 ≤ K) (hk : K ≤ K') {H : Finset L} {a b : V}
    (hs : sep p q K H a b)
    (hder : ∀ t : ℝ, 0 ≤ t → sep p q t H a b →
      ∃ r, HasDerivAt (fun u => corr p q u H a b) r t ∧ 1 - corr p q t H a b ≤ r) :
    1 - corr p q K' H a b ≤ (1 - corr p q K H a b) * Real.exp (K-K') := by
  let F := fun s => 1 - corr p q (K+s) H a b
  have hh : Continuous F :=
    continuous_const.sub ((corr_continuous p q H a b).comp (continuous_const.add continuous_id'))
  have hg (s : ℝ) (hs' : 0 < s) : ∃ z, 1 * F s ≤ z ∧ HasDerivAt F (-z) s := by
    have hle : K ≤ K+s := by linarith
    obtain ⟨r,hr,hz⟩ := hder _ (hK.trans hle) (sep_coupling p q hK hle hs)
    have hu : HasDerivAt (fun x => corr p q (K+x) H a b) r s := by
      apply (hr.scomp s ((hasDerivAt_id' s).const_add K)).congr_deriv
      simp
    exact ⟨r,by rw [one_mul]; exact hz,hu.const_sub 1⟩
  have he := entropy_integrating_factor F 1 hh hg (K'-K) (sub_nonneg.mpr hk)
  simpa only [F,add_sub_cancel,add_zero,neg_mul,one_mul,neg_sub] using he

end Susc.Free.SL.FK

end
end IsingStability.Stopped
