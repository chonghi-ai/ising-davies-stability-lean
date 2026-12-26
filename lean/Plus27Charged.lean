import Plus27Flux

/-! # Transporting a continuous shell coefficient down to the critical point -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open Filter Topology

variable {d : ℕ} {J β βc : ℝ}

theorem charged_above (hJ : 0 ≤ J) (hb : 0 ≤ β) (hm : 0 < slabMStar d J β)
    {w : ℝ} (hf : ∀ r n : ℕ, boxPlus d J β (n+(r+2)) ≤
      (w * ∑ z ∈ shell d r, finiteCorr (β*J) (cube d (r+1)) 0 z) * boxPlus d J β n) :
    Charged d (β*J) w := by
  intro r
  have hl := slabMStar_limit d J β hJ hb
  have he := le_of_tendsto_of_tendsto (hl.comp (tendsto_add_atTop_nat (r+2)))
    (hl.const_mul (w * ∑ z ∈ shell d r, finiteCorr (β*J) (cube d (r+1)) 0 z))
    (Eventually.of_forall (hf r))
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact he) hm

theorem charged_glb (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hf : ∀ b : ℝ, 0 ≤ b → ∀ r n : ℕ, boxPlus d J b (n+(r+2)) ≤
      (w b * ∑ z ∈ shell d r, finiteCorr (b*J) (cube d (r+1)) 0 z) * boxPlus d J b n) :
    Charged d (βc*J) (w βc) := by
  intro r
  have ht : Continuous (fun b : ℝ => w b *
      ∑ z ∈ shell d r, finiteCorr (b*J) (cube d (r+1)) 0 z) :=
    hw.mul (continuous_finsetSum _ fun z _ =>
      (continuous_finite _ _ _).comp (continuous_id.mul continuous_const))
  refine ge_of_tendsto ((ht.tendsto βc).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] βc ≤ 𝓝 βc)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hp := (beta_nonneg hc).trans (le_of_lt hb)
  exact charged_above hJ hp (order_above hJ hc hb) (hf b hp) r

theorem glb_flux (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b) : Charged d (βc*J) (2*(d:ℝ)*(βc*J)) :=
  charged_glb hJ hc (fun b => 2*(d:ℝ)*(b*J))
    (continuous_const.mul (continuous_id.mul continuous_const)) hf

end Susc.Free.SL
end
end IsingStability.Stopped
