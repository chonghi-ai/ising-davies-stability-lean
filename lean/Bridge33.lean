import Block32Main
import Good31Torus
import PureTransverse
import Stationary

/-! The physical profile in the three main statements. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Paper
noncomputable section
open ClockGrid.Schedule.Origin Susc.Free.SL
variable {d : ℕ} {J h β κ : ℝ} (hd : 0 < d) (hj : 0 < J) (hb : 0 ≤ β)

theorem relax_iff :
    GapRelaxation (atTime hd hj.le hb h) ↔ GapRelaxation (uInfinity d J h β) := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      atTime hd hj.le hb h t = uInfinity d J h β t := by
    unfold atTime
    rw [(lemma61 hd hj.le hb h _ 1 le_rfl 5 le_rfl).1]
    exact congrArg (uInfinity d J h β) (max_eq_left ht)
  constructor
  · rintro ⟨C,c,hC,hc,hf⟩
    exact ⟨C,c,hC,hc,fun t ht => (he t ht).ge.trans (hf t ht)⟩
  · rintro ⟨C,c,hC,hc,hf⟩
    exact ⟨C,c,hC,hc,fun t ht => (he t ht).le.trans (hf t ht)⟩

theorem main (hk : 0 ≤ κ) :
    FullTorusCharacterization d J h β (criticalBeta d J).toReal κ (atTime hd hj.le hb h) := by
  unfold FullTorusCharacterization
  rw [relax_iff hd hj hb]
  exact Good.real_torus hd hj hb hk

theorem classical (hr : IsingRegion d h β (criticalBeta d J).toReal) :
    GapRelaxation (atTime hd hj.le hb h) :=
  (relax_iff hd hj hb).mpr (Good.classical hd hj hb hr)

theorem weighted (hk : 0 ≤ κ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < 2*κ + 2*min p (1-p)*rateFloor d J h β) :
    @Weighted.BathConclusions p ⟨p,rfl,hp,hp'⟩ d J h β κ (2*κ + 2*min p (1-p)*rateFloor d J h β) ∧
    @Weighted.FullTorusCharacterization p ⟨p,rfl,hp,hp'⟩ d J h β (criticalBeta d J).toReal κ
      (atTime hd hj.le hb h) := by
  unfold Weighted.FullTorusCharacterization
  rw [relax_iff hd hj hb]
  exact Good.weights hd hj hb hk p hp hp' ha

end
end IsingStability.Stopped.Paper

/-! Stationary cluster points of true time averages for arbitrary starting states. -/
namespace IsingStability.Stopped.Paper
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
variable {U : Type} [Fintype U] [DecidableEq U]

def CesaroPoint (D : EndBlock U) (ρ σ : Block U) : Prop :=
  ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ Tendsto (fun n => orbitMean D ρ (T n)) atTop (𝓝 σ)

theorem cesaro (D : EndBlock U) (hD : IsGKLS D) (ρ : Block U) (hρ : IsState ρ)
    (F : Block U →ₗ[ℝ] ℂ) (hc : ∀ t, 0 ≤ t → F (EntryFlow.flow D t ρ) = F ρ) :
    ∃ σ, CesaroPoint D ρ σ ∧ StationaryState D σ ∧ F σ = F ρ := by
  let T : ℕ → ℝ := fun n => ((n+1 : ℕ) : ℝ)
  have ht (n) : 0 < T n := by unfold T; positivity
  have hu : Tendsto T atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨σ,hσ,φ,hφ,hs⟩ := (state_compact U).tendsto_subseq
    (x := fun n => orbitMean D ρ (T n)) (fun n => orbitMean_state D hD ρ hρ _ (ht n))
  have htop := hu.comp hφ.tendsto_atTop
  refine ⟨σ,⟨T ∘ φ,htop,hs⟩,(stationary_iff_generator D σ).mpr ⟨hσ,?_⟩,?_⟩
  · have hm := (D.toContinuousLinearMap.continuous.tendsto σ).comp hs
    apply norm_eq_zero.mp
    exact tendsto_nhds_unique hm.norm
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => orbitMean_bound D hD ρ hρ _ (ht (φ n)))
        (tendsto_const_nhds.div_atTop htop))
  · have hm := (F.toContinuousLinearMap.continuous.tendsto σ).comp hs
    refine tendsto_nhds_unique hm (tendsto_const_nhds.congr ?_)
    intro n
    have hi := orbit_integrable D ρ _ (ht (φ n)).le
    have he : F (taggedIntegral (T (φ n)) (fun t => EntryFlow.flow D t ρ)) = T (φ n) • F ρ :=
      ((hi.map F.toContinuousLinearMap).congr (g := fun _ => F ρ)
        (fun t h => hc t h.1)).unique (hasTaggedIntegral_const _ _) (ht (φ n)).le
    change F ρ = F (orbitMean D ρ (T (φ n)))
    rw [orbitMean,map_smul,he,inv_smul_smul₀ (ht _).ne']

theorem opposite {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
    (ρ σ : Block (Spin (TorusSite d L))) (hr : IsState ρ) (hs : IsState σ)
    (hp : ρ * globalParity d L = ρ) (hn : σ * globalParity d L = -σ) :
    ∃ x y, CesaroPoint (singleBathGen d L J β) ρ x ∧ CesaroPoint (singleBathGen d L J β) σ y ∧
      StationaryState (singleBathGen d L J β) x ∧ StationaryState (singleBathGen d L J β) y ∧
      matrixTrace _ (x * globalParity d L) = 1 ∧ matrixTrace _ (y * globalParity d L) = -1 ∧ x ≠ y := by
  let F : Block (Spin (TorusSite d L)) →ₗ[ℝ] ℂ :=
    { toFun := fun x => matrixTrace _ (x * globalParity d L)
      map_add' := by intro x y; rw [add_mul,map_add]
      map_smul' := by intro c x; rw [smul_mul_assoc,map_smul];rfl }
  have hc (M : Block (Spin (TorusSite d L))) (t : ℝ) (_ : 0 ≤ t) :
      F (EntryFlow.flow (singleBathGen d L J β) t M) = F M := singleBath_expectation hl J β M t
  obtain ⟨x,hx,hx',hx''⟩ := cesaro _ (singleBath_gkls _ _ _ _) ρ hr F (hc ρ)
  obtain ⟨y,hy,hy',hy''⟩ := cesaro _ (singleBath_gkls _ _ _ _) σ hs F (hc σ)
  have ha : F x = 1 := hx''.trans (by change matrixTrace _ (ρ * _) = 1; rw [hp,hr.2])
  have hz : F y = -1 := hy''.trans (by change matrixTrace _ (σ * _) = -1; rw [hn,map_neg,hs.2])
  refine ⟨x,y,hx,hy,hx',hy',ha,hz,?_⟩
  intro h
  rw [h,hz] at ha
  norm_num at ha

end
end IsingStability.Stopped.Paper
