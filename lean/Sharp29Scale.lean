import Sharp29

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL.FK

variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (p q : L → V) {K K' c : ℝ}

theorem scaled (hK : 0 ≤ K) (hk : K ≤ K') {H : Finset L} {a b : V}
    (hs : ∀ S : Finset V, a ∈ S → b ∉ S → c ≤ cost p q K H a S) :
    1 - corr p q K' H a b ≤ (1 - corr p q K H a b) * Real.exp (c*(K-K')) := by
  let F := fun s => 1 - corr p q (K+s) H a b
  have hh : Continuous F :=
    continuous_const.sub ((corr_continuous p q H a b).comp (continuous_const.add continuous_id'))
  have hg (s : ℝ) (hs' : 0 < s) : ∃ z, c * F s ≤ z ∧ HasDerivAt F (-z) s := by
    have hle : K ≤ K+s := by linarith
    have hc (S : Finset V) (ha : a ∈ S) (hb : b ∉ S) :
        c ≤ cost p q (K+s) H a S := (hs S ha hb).trans (cost_coupling p q hK hle _ _ _)
    obtain ⟨r,hr,hz⟩ := derivative p q H a b (hK.trans hle) hc
    have hu : HasDerivAt (fun x => corr p q (K+x) H a b) r s := by
      apply (hr.scomp s ((hasDerivAt_id' s).const_add K)).congr_deriv
      simp
    exact ⟨r,hz,hu.const_sub 1⟩
  have he := entropy_integrating_factor F c hh hg (K'-K) (sub_nonneg.mpr hk)
  simpa only [F,add_sub_cancel,add_zero,neg_mul,←mul_neg,neg_sub] using he

variable {d : ℕ} {J β β' : ℝ}

def AllCuts (d : ℕ) (K c : ℝ) :=
  ∀ (N : ℕ) (i : ↥(cube d N)), i.val = 0 → ∀ S : Finset (Vertex d N),
    some i ∈ S → none ∉ S → c ≤ cost p0 q0 K (H d N) (some i) S

theorem scaled_order (hJ : 0 ≤ J) (hb : 0 ≤ β) (hb' : β ≤ β')
    (hs : AllCuts d (β*J) c) :
    1 - Real.exp (c*(β*J-β'*J)) ≤ slabMStar d J β' := by
  apply le_ciInf
  intro N
  let i : ↥(cube d N) := ⟨0,zero_in _ _⟩
  have he := scaled p0 q0 (mul_nonneg hb hJ)
    (mul_le_mul_of_nonneg_right hb' hJ) (hs N i rfl)
  rw [ghost_centre J β' i rfl,ghost_centre J β i rfl] at he
  linarith only [he,mul_nonneg (boxPlus_nonneg hJ hb d N) (Real.exp_pos (c*(β*J-β'*J))).le]

theorem cheap (hJ : 0 < J) (hb : 0 ≤ β) (he : ENNReal.ofReal β < criticalBeta d J)
    (hc : 0 < c) :
    ∃ (N : ℕ) (i : ↥(cube d N)) (S : Finset (Vertex d N)), i.val = 0 ∧ some i ∈ S ∧
      none ∉ S ∧ cost p0 q0 (β*J) (H d N) (some i) S < c := by
  by_contra! h
  have hs : AllCuts d (β*J) c := fun N i hi S => h N i S hi
  obtain ⟨u,h₁,h₂⟩ := exists_between he
  have ht := ENNReal.ofReal_toReal (h₂.trans_le le_top).ne
  have hu : β < u.toReal := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mp (by rwa [ht])
  have hm : 0 < slabMStar d J u.toReal := by
    apply lt_of_lt_of_le _ (scaled_order hJ.le hb hu.le hs)
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hc (sub_neg.mpr (mul_lt_mul_of_pos_right hu hJ))))
  have hm' : u.toReal ∈ orderedSet d J := ⟨ENNReal.toReal_nonneg,hm⟩
  exact h₂.not_ge (ht ▸ (show criticalBeta d J ≤ ENNReal.ofReal u.toReal from
    sInf_le (Set.mem_image_of_mem _ hm')))

end Susc.Free.SL.FK

end
end IsingStability.Stopped
