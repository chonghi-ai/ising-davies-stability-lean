import CoverContract
import RecheckDrop
import FlowContraction
import RecheckExternal
import SupportPatch
import StationaryFlow
import Lemma32
import Lemma31
import StoppedDuhamel
import ObservableNorm
import FixedPerturb
import AppendixA
import TorusLimit
import Reverse26Solve

/-! ## Lim32Test -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {U : Type} [Fintype U] [DecidableEq U]

theorem op_test (A : Block U) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ M : Block U, traceNorm M ≤ 1 → ‖matrixTrace U (M * A)‖ ≤ C) :
    ‖A‖ ≤ C := by
  cases isEmpty_or_nonempty U with
  | inl hn =>
    rw [show A = 0 by ext i; exact isEmptyElim i,norm_zero]
    exact hc
  | inr hn =>
    by_cases hz : A = 0
    · rwa [hz,norm_zero]
    have hp := norm_pos_iff.mpr hz
    have hh : (star A * A).IsHermitian := by
      rw [Matrix.star_eq_conjTranspose]
      exact Matrix.isHermitian_conjTranspose_mul_self A
    obtain ⟨v,hv,he⟩ := hermitian_pure_attains _ hh
    have ha : traceNorm (pureBlock v * star A) ≤ ‖A‖ := by
      apply traceNorm_le
      intro O hO
      rw [Matrix.mul_assoc]
      refine (psd_trace_mul_bound _ _ (pureBlock_psd v)).trans ?_
      rw [hv,Complex.one_re,one_mul]
      exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hO).trans_eq (norm_star A))
    have hm : traceNorm (‖A‖⁻¹ • (pureBlock v * star A)) ≤ 1 := by
      rw [traceNorm_smul,abs_of_pos (inv_pos.mpr hp)]
      exact (mul_le_mul_of_nonneg_left ha (inv_pos.mpr hp).le).trans_eq (inv_mul_cancel₀ hp.ne')
    have hu := h _ hm
    rw [Matrix.smul_mul,Matrix.mul_assoc,map_smul,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hp).le,he,CStarRing.norm_star_mul_self,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] at hu
    exact hu

theorem dual_bounded {G W : EndBlock U}
    (hp : ∀ M O, matrixTrace U (G M * O) = matrixTrace U (M * W O)) {C : ℝ}
    (hc : 0 ≤ C) (hb : ∀ x ∈ traceBall G, x ≤ C) (f : Block U) :
    ‖W f‖ ≤ C * ‖f‖ := by
  refine op_test _ _ (mul_nonneg hc (norm_nonneg _)) fun M hm => ?_
  rw [← hp, mul_comm C]
  exact (traceNorm_test_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (hb _ ⟨M,hm,rfl⟩) (norm_nonneg _))

end
end IsingStability.Stopped.Cover


/-! ## Lim32Bound -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {U : Type} [Fintype U] [DecidableEq U]

theorem trace_bdd {G W : EndBlock U}
    (hp : ∀ M O, matrixTrace U (G M * O) = matrixTrace U (M * W O)) :
    BddAbove (traceBall G) := by
  refine ⟨inducedNorm W, ?_⟩
  rintro x ⟨M,hM,rfl⟩
  apply traceNorm_le
  intro O hO
  rw [hp]
  exact (traceNorm_test_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hM).trans
      ((inducedNorm_bound _ _).trans (mul_le_of_le_one_right (inducedNorm_nonneg _) hO)))

theorem dual_size {G W : EndBlock U}
    (hp : ∀ M O, matrixTrace U (G M * O) = matrixTrace U (M * W O)) (f : Block U) :
    ‖W f‖ ≤ traceSize G * ‖f‖ :=
  dual_bounded hp (traceSize_nonneg _) (fun _ h => le_csSup (trace_bdd hp) h) f

theorem dual_diff {D E : EndBlock U} (hd : IsGKLS D) (he : IsGKLS E) (f : Block U) :
    ‖observableDual E f - observableDual D f‖ ≤ traceSize (E - D) * ‖f‖ := by
  refine dual_size (G := E-D) (W := observableDual E - observableDual D) ?_ f
  intro M O
  rw [LinearMap.sub_apply,LinearMap.sub_apply,Matrix.sub_mul,Matrix.mul_sub,map_sub,map_sub,
    observableDual_trace E he,observableDual_trace D hd]

end
end IsingStability.Stopped.Cover


/-! ## Compare32Final -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

section

variable {V : Type} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (Q : V → Prop) [DecidablePred Q]

omit [Fintype V] [DecidableEq V] in
theorem patch_comm (h : ∀ i, P i → ¬ Q i) (σ : Spin V)
    (u : Spin {x // P x}) (v : Spin {x // Q x}) :
    supportPatch P (supportPatch Q σ v) u = supportPatch Q (supportPatch P σ u) v := by
  funext x
  by_cases hp : P x
  · rw [supportPatch_pos _ _ _ _ hp, supportPatch_neg _ _ _ _ (h x hp),
        supportPatch_pos _ _ _ _ hp]
  rw [supportPatch_neg _ _ _ _ hp]
  by_cases hq : Q x
  · rw [supportPatch_pos _ _ _ _ hq, supportPatch_pos _ _ _ _ hq]
  rw [supportPatch_neg _ _ _ _ hq, supportPatch_neg _ _ _ _ hq, supportPatch_neg _ _ _ _ hp]

omit [Fintype V] [DecidableEq V] [DecidablePred P] in
theorem patch_out (h : ∀ i, P i → ¬ Q i) (σ : Spin V) (v : Spin {x // Q x}) :
    (fun x : {x // P x} => supportPatch Q σ v x.val) = (fun x => σ x.val) :=
  funext fun x => supportPatch_neg _ _ _ _ (h x.val x.property)

theorem kernel (K : EndBlock (Spin {i // P i})) (hK : IsGKLS K)
    (M : Block (Spin V)) (σ τ : Spin V) :
    onSupport P K M σ τ = ∑ x : Spin {i // P i} × Spin {i // P i},
      M (supportPatch P σ x.1) (supportPatch P τ x.2) *
        K (Matrix.single x.1 x.2 1) (fun i => σ i.val) (fun i => τ i.val) := by
  rw [onSupport_patch,Fintype.sum_prod_type]
  rw [block_decompose (Matrix.of fun u v => M (supportPatch P σ u) (supportPatch P τ v))]
  simp only [map_sum,hK.map_csmul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]

theorem commute_local (h : ∀ i, P i → ¬ Q i)
    (K : EndBlock (Spin {i // P i})) (H : EndBlock (Spin {i // Q i}))
    (hK : IsGKLS K) (hH : IsGKLS H) : Commute (onSupport P K) (onSupport Q H) := by
  have h' (i : V) (hi : Q i) : ¬ P i := fun hp => h i hp hi
  show onSupport P K * onSupport Q H = onSupport Q H * onSupport P K
  apply LinearMap.ext
  intro M
  apply Matrix.ext
  intro σ τ
  change onSupport P K (onSupport Q H M) σ τ = onSupport Q H (onSupport P K M) σ τ
  simp only [kernel P K hK,kernel Q H hH,Finset.sum_mul,patch_out P Q h,
    patch_out Q P h',patch_comm P Q h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_right_comm _ _ _

end

section

variable {V A : Type} [Fintype V] [Fintype A]

def touches (U W : V → Prop) : Prop := ∃ x, U x ∧ W x

theorem load_sum (U : V → Prop) [DecidablePred U] (W : A → V → Prop)
    [∀ j, DecidablePred (W j)] (w : A → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, if touches U (W j) then w j else 0) ≤
      ∑ x ∈ Finset.univ.filter U, ∑ j, if W j x then w j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp (x : V) : 0 ≤ if W j x then w j else 0 := by split <;> simp [hw]
  split
  · rename_i he
    obtain ⟨x,hx,hj⟩ := he
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => if W j x then w j else 0)
      (fun x _ => hp x) (Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩))
    rw [ite_eq_left hj]
  exact Finset.sum_nonneg fun x _ => hp x

variable [DecidableEq V]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem joint_load (hc : LocalCover R P D E F a r T B S) (hs : 0 ≤ S) (i : V) :
    (∑ j, if touches (R i) (R j) then traceSize (E j - D j) else 0) +
    (∑ j, if touches (R i) (P j) then traceSize (F j) else 0) ≤ (a : ℝ)*S := by
  refine le_trans (add_le_add (load_sum (R i) R (fun j => traceSize (E j-D j))
    (fun _ => traceSize_nonneg _)) (load_sum (R i) P (fun j => traceSize (F j))
    (fun _ => traceSize_nonneg _))) ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (fun x _ => hc.change x)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.size i)) hs

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [Fintype A]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

def mixed (U : V → Prop) (W : A → V → Prop)
    (X Y : A → EndBlock (Spin V)) (j : A) :=
  if touches U (W j) then X j else Y j

omit [Fintype V] [DecidableEq V] [Fintype A] in
theorem mix_add (U : V → Prop) (W : A → V → Prop)
    (X Y : A → EndBlock (Spin V)) (j : A) :
    Y j - mixed U W X Y j = if touches U (W j) then Y j - X j else 0 := by
  unfold mixed
  split <;> simp

theorem disjoint_terms {U W : V → Prop} [DecidablePred U] [DecidablePred W]
    {G H : EndBlock (Spin V)} (h : ¬ touches U W)
    (hG : ∃ K, IsGKLS K ∧ G = onSupport U K)
    (hH : ∃ K, IsGKLS K ∧ H = onSupport W K) : Commute G H := by
  obtain ⟨K,hK,rfl⟩ := hG
  obtain ⟨Y,hY,rfl⟩ := hH
  exact commute_local U W (fun x hx hw => h ⟨x,hx,hw⟩) K Y hK hY

theorem local_gkls {U : V → Prop} [DecidablePred U] {G : EndBlock (Spin V)}
    (hG : ∃ K, IsGKLS K ∧ G = onSupport U K) : IsGKLS G := by
  obtain ⟨K,hK,rfl⟩ := hG
  exact onSupport_gkls U hK

theorem mix_site (hc : LocalCover R P D E F a r T B S) (i j : V) :
    IsGKLS (mixed (R i) R D E j) ∧ Commute (D i) (mixed (R i) R D E j) := by
  unfold mixed
  split
  · exact ⟨local_gkls (hc.refSite j),hc.commute i j⟩
  · rename_i h
    exact ⟨local_gkls (hc.newSite j),disjoint_terms h (hc.refSite i) (hc.newSite j)⟩

theorem mix_extra (hc : LocalCover R P D E F a r T B S) (i : V) (j : A) :
    IsGKLS (mixed (R i) P 0 F j) ∧ Commute (D i) (mixed (R i) P 0 F j) := by
  unfold mixed
  split
  · exact ⟨.zero, Commute.zero_right _⟩
  · rename_i h
    exact ⟨local_gkls (hc.extra j),disjoint_terms h (hc.refSite i) (hc.extra j)⟩

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [Fintype A]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem split (hc : LocalCover R P D E F a r T B S) (i : V) :
    ∃ K, IsGKLS K ∧ Commute (D i) K ∧
      D i + K = (∑ j, mixed (R i) R D E j) + ∑ j, mixed (R i) P 0 F j := by
  let Y := mixed (R i) R D E
  let Z := mixed (R i) P 0 F
  let s := Finset.univ.erase i
  have hy : Y i = D i := ite_eq_left (show touches (R i) (R i) from ⟨i,hc.covers i,hc.covers i⟩)
  refine ⟨(∑ j ∈ s, Y j) + ∑ j, Z j, .add ?_ ?_, Commute.add_right ?_ ?_, ?_⟩
  · exact IsGKLS.sum s Y fun j _ => (mix_site hc i j).1
  · exact IsGKLS.sum _ Z fun j _ => (mix_extra hc i j).1
  · exact Commute.sum_right s Y _ fun j _ => (mix_site hc i j).2
  · exact Commute.sum_right _ Z _ fun j _ => (mix_extra hc i j).2
  · have he : D i + ∑ j ∈ s, Y j = ∑ j, Y j := by
      rw [← hy]
      exact Finset.add_sum_erase _ Y (Finset.mem_univ i)
    rw [← add_assoc,he]

omit [DecidableEq V] [∀ i, DecidablePred (R i)] [∀ j, DecidablePred (P j)] in
theorem difference (i : V) :
    ((∑ j, E j) + ∑ j, F j) - ((∑ j, mixed (R i) R D E j) + ∑ j, mixed (R i) P 0 F j) =
      (∑ j, if touches (R i) (R j) then E j - D j else 0) +
        ∑ j, if touches (R i) (P j) then F j else 0 := by
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  simp only [mix_add,Pi.zero_apply,sub_zero]

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Type} [Fintype A]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem subfamily (W : A → EndBlock (Spin V)) (p : A → Prop) [DecidablePred p]
    (M : Block (Spin V)) {u b : ℝ}
    (hw : ∀ j, ‖observableDual (W j) M‖ ≤ b * (r:ℝ) * traceSize (W j) * u) :
    ‖observableDual (∑ j, if p j then W j else 0) M‖ ≤
      b * (r:ℝ) * (∑ j, if p j then traceSize (W j) else 0) * u := by
  rw [dual_sum,sum_at,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hj : p j
  · simpa only [ite_eq_left hj] using hw j
  have hz : observableDual (0 : EndBlock (Spin V)) M = 0 := by
    ext i j
    simp only [observableDual_apply,LinearMap.zero_apply,Matrix.zero_mul,map_zero,Matrix.zero_apply]
  simp only [ite_eq_right hj,hz,norm_zero,mul_zero,zero_mul,le_refl]

theorem comparison_with (hc : LocalCover R P D E F a r T B S) (_har : a ≤ r) (hs : 0 ≤ S) {b : ℝ} (hb : 0 ≤ b)
    (i : V) :
    ∃ K, IsGKLS K ∧ Commute (D i) K ∧ ∀ (M : Block (Spin V)) (u : ℝ), 0 ≤ u →
      (∀ j, ‖observableDual (E j - D j) M‖ ≤ b * (r:ℝ) * traceSize (E j - D j) * u) →
      (∀ j, ‖observableDual (F j) M‖ ≤ b * (r:ℝ) * traceSize (F j) * u) →
      ‖observableDual (((∑ j, E j) + ∑ j, F j) - (D i + K)) M‖ ≤ b * (a:ℝ) * r * S * u := by
  obtain ⟨K,hg,hk,he⟩ := split hc i
  refine ⟨K,hg,hk,?_⟩
  intro M u hu h₁ h₂
  rw [he,difference,dual_add,LinearMap.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    (subfamily (fun j => E j - D j) (fun j => touches (R i) (R j)) M h₁)
    (subfamily F (fun j => touches (R i) (P j)) M h₂)).trans ?_)
  rw [← add_mul,← mul_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (joint_load hc hs i)
    (by positivity : (0:ℝ) ≤ b * r)) hu).trans ?_
  exact le_of_eq (by ring)

theorem comparison (hc : LocalCover R P D E F a r T B S) (_har : a ≤ r) (hs : 0 ≤ S)
    (i : V) :
    ∃ K, IsGKLS K ∧ Commute (D i) K ∧ ∀ (M : Block (Spin V)) (u : ℝ), 0 ≤ u →
      (∀ j, ‖observableDual (E j - D j) M‖ ≤ 2 * (r:ℝ) * traceSize (E j - D j) * u) →
      (∀ j, ‖observableDual (F j) M‖ ≤ 2 * (r:ℝ) * traceSize (F j) * u) →
      ‖observableDual (((∑ j, E j) + ∑ j, F j) - (D i + K)) M‖ ≤ 2 * (a:ℝ) * r * S * u :=
  comparison_with hc _har hs (by norm_num : (0:ℝ) ≤ 2) i

end

end
end IsingStability.Stopped.Cover


/-! ## Lim32Ready -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {U : Type} [Fintype U] [DecidableEq U]

variable {D Q : EndBlock U} (hl : ∀ M, Tendsto (fun t => EntryFlow.flow D t M) atTop (𝓝 (Q M)))
include hl

theorem dual_limit (f : Block U) :
    Tendsto (fun t => flowDual D t f) atTop (𝓝 (observableDual Q f)) := by
  have h (i j : U) : Tendsto (fun t => flowDual D t f i j) atTop (𝓝 (observableDual Q f i j)) :=
    ((matrixTrace U).continuous_of_finiteDimensional.tendsto _).comp
      ((hl (Matrix.single j i 1)).mul (tendsto_const_nhds (x := f)))
  have hs := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    fun j _ => (h i j).smul_const (Matrix.single i j (1:ℂ)))
  simpa only [← block_decompose] using hs

theorem limit_pair (hd : IsGKLS D) (M f : Block U) :
    matrixTrace U (Q M * f) = matrixTrace U (M * observableDual Q f) := by
  have hc := (matrixTrace U).continuous_of_finiteDimensional
  have h₁ := (hc.tendsto _).comp ((hl M).mul (tendsto_const_nhds (x := f)))
  have h₂ := (hc.tendsto _).comp ((tendsto_const_nhds (x := M)).mul (dual_limit hl f))
  simp only [Function.comp_def,trace_flow_dual_real D hd] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

theorem limit_bound (hd : IsGKLS D) (f : Block U) : ‖observableDual Q f‖ ≤ ‖f‖ := by
  apply le_of_tendsto (dual_limit hl f).norm
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [flowDual_eq_exp D hd]
  exact flow_contraction D hd _ ht f

theorem limit_absorb (hd : IsGKLS D) (s : ℝ) (f : Block U) :
    flowDual D s (observableDual Q f) = observableDual Q f ∧
    observableDual Q (flowDual D s f) = observableDual Q f := by
  have h : Tendsto (fun t => flowDual D (s+t) f) atTop (𝓝 (observableDual Q f)) :=
    (dual_limit hl f).comp (tendsto_atTop_add_const_left atTop s tendsto_id)
  constructor
  · simp only [flowDual_add D hd] at h
    exact tendsto_nhds_unique (((flowDual D s).continuous_of_finiteDimensional.tendsto _).comp
      (dual_limit hl f)) h
  · simp only [add_comm s,flowDual_add D hd] at h
    exact tendsto_nhds_unique (dual_limit hl _) h

theorem limit_idem (hd : IsGKLS D) (f : Block U) :
    observableDual Q (observableDual Q f) = observableDual Q f := by
  have h := dual_limit hl (observableDual Q f)
  simp only [fun t => (limit_absorb hl hd t f).1] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

theorem limit_kernel (hd : IsGKLS D) (f : Block U) :
    observableDual D (observableDual Q f) = 0 := by
  ext i j
  have h := flowDual_deriv D hd (observableDual Q f) i j
  simp only [fun t => (limit_absorb hl hd t f).1] at h
  exact h.unique (hasDerivAt_const (0:ℝ) _)

theorem limit_exact (hd : IsGKLS D) (f : Block U) :
    observableDual Q f = f ↔ observableDual D f = 0 := by
  constructor
  · intro h
    exact (congrArg (observableDual D) h).symm.trans (limit_kernel hl hd f)
  · intro h
    have hu := dual_limit hl f
    simp only [flowDual_eq_exp D hd,fixed_of_generator_zero _ _ h] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds

end
end IsingStability.Stopped.Cover

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {U : Type} [Fintype U] [DecidableEq U]

variable {D K : EndBlock U}

omit [DecidableEq U] in
theorem op_comm (hc : Commute D K) : Commute (EntryFlow.op D) (EntryFlow.op K) := by
  show EntryFlow.op D * EntryFlow.op K = EntryFlow.op K * EntryFlow.op D
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun e : EndBlock U => EntryFlow.encode (e (EntryFlow.decode v))) hc.eq

theorem scalar_comm {E : Type} [NormedRing E] [NormedAlgebra ℝ E] {x y : E}
    (h : Commute x y) (s t : ℝ) : Commute (s • x) (t • y) :=
  (h.smul_left s).smul_right t

omit [DecidableEq U] in
theorem commuting (hc : Commute D K) (s t : ℝ) (M : Block U) :
    EntryFlow.flow D s (EntryFlow.flow K t M) = EntryFlow.flow K t (EntryFlow.flow D s M) := by
  let +nondep : NormedAlgebra ℚ (EntryFlow.Operator U) := .restrictScalars ℚ ℝ _
  have h := scalar_comm (op_comm hc) s t
  have he : NormedSpace.exp (s • EntryFlow.op D) * NormedSpace.exp (t • EntryFlow.op K) =
      NormedSpace.exp (t • EntryFlow.op K) * NormedSpace.exp (s • EntryFlow.op D) := by
    rw [← NormedSpace.exp_add_of_commute h,add_comm,NormedSpace.exp_add_of_commute h.symm]
  exact congrArg (fun e : EntryFlow.Operator U => EntryFlow.decode (e (EntryFlow.encode M))) he

omit [DecidableEq U] in
theorem composed (hc : Commute D K) (s : ℝ) (M : Block U) :
    EntryFlow.flow (D+K) s M = EntryFlow.flow D s (EntryFlow.flow K s M) := by
  let +nondep : NormedAlgebra ℚ (EntryFlow.Operator U) := .restrictScalars ℚ ℝ _
  have h := scalar_comm (op_comm hc) s s
  have he : NormedSpace.exp (s • EntryFlow.op (D+K)) =
      NormedSpace.exp (s • EntryFlow.op D) * NormedSpace.exp (s • EntryFlow.op K) := by
    rw [show EntryFlow.op (D+K) = EntryFlow.op D + EntryFlow.op K from rfl,smul_add,
      NormedSpace.exp_add_of_commute h]
  exact congrArg (fun e : EntryFlow.Operator U => EntryFlow.decode (e (EntryFlow.encode M))) he

theorem dual_commute (hd : IsGKLS D) (hk : IsGKLS K) (hc : Commute D K) (s t : ℝ) (f : Block U) :
    flowDual D s (flowDual K t f) = flowDual K t (flowDual D s f) := by
  apply matrixTrace_separates
  intro M
  rw [← trace_flow_dual_real D hd,← trace_flow_dual_real K hk,
    commuting hc.symm t s,trace_flow_dual_real D hd,trace_flow_dual_real K hk]

theorem dual_compose (hd : IsGKLS D) (hk : IsGKLS K) (hc : Commute D K) (s : ℝ) (f : Block U) :
    flowDual (D+K) s f = flowDual K s (flowDual D s f) := by
  apply flowDual_unique _ (.add hd hk)
  intro M
  rw [composed hc,trace_flow_dual_real D hd,trace_flow_dual_real K hk]

end
end IsingStability.Stopped.Cover

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {U : Type} [Fintype U] [DecidableEq U]

variable {D Q : EndBlock U} {T : ℝ} (hd : IsGKLS D)
    (hl : ∀ M, Tendsto (fun t => EntryFlow.flow D t M) atTop (𝓝 (Q M)))
include hd hl

theorem limit_commute {K : EndBlock U} (hk : IsGKLS K) (hc : Commute D K)
    (s : ℝ) (f : Block U) :
    observableDual Q (flowDual K s f) = flowDual K s (observableDual Q f) := by
  have h := dual_limit hl (flowDual K s f)
  simp only [fun t => dual_commute hd hk hc t s f] at h
  exact tendsto_nhds_unique h (((flowDual K s).continuous_of_finiteDimensional.tendsto _).comp
    (dual_limit hl f))

theorem half_bound (hh : ∀ x ∈ diamondBall (flowLinear D T - Q), x ≤ 1/2) (f : Block U) :
    ‖flowDual D T f - observableDual Q f‖ ≤ 1/2 * ‖f‖ := by
  refine dual_bounded (G := flowLinear D T - Q) (W := flowDual D T - observableDual Q)
    ?_ (by norm_num) (fun _ h => hh _ (trace_in_diamond _ h)) f
  intro M O
  rw [LinearMap.sub_apply,LinearMap.sub_apply,Matrix.sub_mul,Matrix.mul_sub,map_sub,map_sub,
    flowLinear_apply,trace_flow_dual_real D hd,limit_pair hl hd]

theorem step_near (ht : 0 ≤ T) (hh : ∀ x ∈ diamondBall (flowLinear D T - Q), x ≤ 1/2)
    {K : EndBlock U} (hk : IsGKLS K) (hc : Commute D K) (f g : Block U)
    (hg : observableDual Q g = g) :
    ‖flowDual (D+K) T f - observableDual Q (flowDual (D+K) T f)‖ ≤ 1/2 * ‖f-g‖ := by
  have hdf : flowDual D T g = g := by
    have h := (limit_absorb hl hd T g).1
    rwa [hg] at h
  rw [dual_compose hd hk hc,limit_commute hd hl hk hc,(limit_absorb hl hd T f).2,← map_sub,
    flowDual_eq_exp K hk]
  apply (flow_contraction K hk _ ht _).trans
  have h := half_bound hd hl hh (f-g)
  rwa [map_sub,map_sub,hdf,hg,sub_sub_sub_cancel_right] at h

end
end IsingStability.Stopped.Cover

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {U : Type} [Fintype U] [DecidableEq U]

variable {V : Type} [Fintype V] [DecidableEq V] {i : V}
    {D Q : EndBlock (Spin V)} {T : ℝ}
    (hd : IsGKLS D) (ht : 0 ≤ T)
    (hb : ∀ M, observableDual D M = 0 → ∀ z, spinAd i z M = M)
    (hl : ∀ M, Tendsto (fun t => EntryFlow.flow D t M) atTop (𝓝 (Q M)))
    (hh : ∀ x ∈ diamondBall (flowLinear D T - Q), x ≤ 1/2)

include hd ht hb hl hh

theorem ready_near :
    (∀ f z, spinAd i z (observableDual Q f) = observableDual Q f) ∧
    (∀ g, observableDual Q (observableDual Q g) = observableDual Q g) ∧
    ∀ K, IsGKLS K → Commute D K → ∀ f g, observableDual Q g = g →
      ‖flowDual (D+K) T f - observableDual Q (flowDual (D+K) T f)‖ ≤ 1/2 * ‖f-g‖ :=
  ⟨fun f => hb _ (limit_kernel hl hd f),limit_idem hl hd,
    fun _ hk hc => step_near hd hl ht hh hk hc⟩

theorem ready :
    (∀ f, ‖observableDual Q f‖ ≤ ‖f‖) ∧
    (∀ f z, spinAd i z (observableDual Q f) = observableDual Q f) ∧
    ∀ K, IsGKLS K → Commute D K → ∀ f,
      ‖flowDual (D+K) T f - observableDual Q (flowDual (D+K) T f)‖ ≤
        1/2 * ‖f-observableDual Q f‖ := by
  obtain ⟨h₁,h₂,h₃⟩ := ready_near hd ht hb hl hh
  exact ⟨limit_bound hl hd,h₁,fun K hk hc f => h₃ K hk hc f _ (h₂ f)⟩

end
end IsingStability.Stopped.Cover



/-! ## Block32Twirl -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]

theorem twirl_residual (i : V) (f : Block (Spin V)) :
    ‖f - spinTwirl i f‖ ≤ 3/2 * ‖f‖ := by
  let x := spinAd i false
  let z := spinAd i true
  have he : f - spinTwirl i f = (1/4 : ℝ) •
      ((f - x f) + (f - z f) + (f - z (x f))) := by
    simp only [spinTwirl,spinHalf_apply,map_smul,map_add,x,z]
    module
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)))
      (norm_sub_le _ _))) (by norm_num : (0:ℝ) ≤ 1/4)).trans
  simp only [x,z,spinAd_norm]
  linarith

theorem twirl_fixed (i : V) (f : Block (Spin V)) (hf : ∀ z, spinAd i z f = f) :
    spinTwirl i f = f := by
  rw [spinTwirl,spinHalf_apply,spinHalf_apply,map_smul,map_add,hf,hf]
  module

def Close (f : Block (Spin V)) (u : ℝ) : Prop :=
  ∀ i : V, ∃ g, (∀ z, spinAd i z g = g) ∧ ‖f - g‖ ≤ u

theorem twirl_close (i : V) {u : ℝ} {f : Block (Spin V)} (hf : Close f u) :
    ‖f - spinTwirl i f‖ ≤ 3/2 * u := by
  obtain ⟨g,hg,he⟩ := hf i
  have h := twirl_residual i (f-g)
  rw [show spinTwirl i (f-g) = spinTwirl i f - spinTwirl i g by
    simp only [spinTwirl,map_sub],twirl_fixed i g hg,sub_sub_sub_cancel_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem twirl_preserves (i : V) {u : ℝ} {f : Block (Spin V)} (hf : Close f u) :
    Close (spinTwirl i f) u := by
  intro j
  obtain ⟨g,hg,he⟩ := hf j
  refine ⟨spinTwirl i g,fun z => by rw [spinTwirl_comm,hg],?_⟩
  rw [spinTwirl,spinTwirl,← map_sub,← map_sub]
  exact (spinHalf_norm _ _ _).trans ((spinHalf_norm _ _ _).trans he)

end
end IsingStability.Stopped.Cover


/-! ## Block32Sweep -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]

variable {u : ℝ} {f : Block (Spin V)} (P : V → Prop) [DecidablePred P]

theorem sweep (hf : Close f u) (s : Finset V) (hs : ∀ i ∈ s, P i) :
    ∃ M : Block (Spin V),
      (∀ i ∈ s, ∀ z, spinAd i z M = M) ∧
      (∀ a b, sectorMean P M a b = sectorMean P f a b) ∧
      Close M u ∧
      ‖f - M‖ ≤ 3/2 * s.card * u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f, by simp, fun _ _ => rfl, hf, by simp⟩
  | @insert i s hi ih =>
    have hpi := hs i (Finset.mem_insert_self _ _)
    obtain ⟨M,hm,ht,hq,hd⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    refine ⟨spinTwirl i M, ?_, ?_, twirl_preserves i hq, ?_⟩
    · intro j hj z
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact spinTwirl_fix _ _ _
      · rw [spinTwirl_comm, hm j hj]
    · intro a b
      rw [spinTwirl, sectorMean_spinHalf P i hpi, sectorMean_spinHalf P i hpi, ht]
    · rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (norm_sub_le_norm_sub_add_norm_sub f M _).trans
        ((add_le_add hd (twirl_close i hq)).trans_eq (by ring))

theorem average (hf : Close f u) :
    ‖f - pauliAverage P f‖ ≤ 3/2 * (Finset.univ.filter P).card * u := by
  obtain ⟨M,hm,ht,_,hd⟩ := sweep P hf (Finset.univ.filter P)
    fun _ h => (Finset.mem_filter.mp h).2
  have fix : ∀ i, P i → ∀ z, spinAd i z M = M :=
    fun i hi => hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have he : pauliAverage P f = pauliAverage P M := by
    ext σ τ
    simp only [pauliAverage, Matrix.of_apply, ht]
  rw [he, spinAd_fixed_average P M fix]
  exact hd

theorem scalar (hf : Close f u) :
    ‖f - normalizedSpinTrace f • (1 : Block (Spin V))‖ ≤ 3/2 * Fintype.card V * u := by
  simpa only [pauliAverage_all, Finset.filter_true, Finset.card_univ] using
    average (fun _ => True) hf

theorem supported (hu : 0 ≤ u) (hf : Close f u) (D : EndBlock (Spin V)) {r : ℕ}
    (hr : (Finset.univ.filter P).card ≤ r)
    (hn : ∀ M, ‖observableDual D M‖ ≤ traceSize D * ‖M‖)
    (hz : ∀ M, observableDual D (pauliAverage P M) = 0) :
    ‖observableDual D f‖ ≤ 3/2 * r * traceSize D * u := by
  have ha := (average P hf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num)) hu)
  calc
    _ = ‖observableDual D (f - pauliAverage P f)‖ := by rw [map_sub,hz,sub_zero]
    _ ≤ _ := (hn _).trans ((mul_le_mul_of_nonneg_left ha (traceSize_nonneg D)).trans_eq
      (by ring))

end
end IsingStability.Stopped.Cover


/-! ## Block32Integral -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology
variable {U : Type} [Fintype U] [DecidableEq U]

theorem flow_apply (D : EndBlock U) (T : ℝ) (hT : 0 ≤ T) (f : Block U) :
    evolveAt D.toContinuousLinearMap T f = EntryFlow.flow D T f := by
  let dec : EntryFlow.Coords U →L[ℝ] Block U :=
    { toFun := EntryFlow.decode
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by
        apply continuous_matrix
        intro i j
        exact continuous_apply (i,j) }
  exact no_flux_intertwines D.toContinuousLinearMap (EntryFlow.op D) dec
    (fun x => rfl) hT (EntryFlow.encode f)

theorem integral_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T c : ℝ} {f : ℝ → X} {x : X} (ht : 0 ≤ T)
    (hi : HasTaggedIntegral T f x) (hb : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ c) :
    ‖x‖ ≤ T*c := by
  refine le_of_tendsto (hi.tendsto_right ht).norm ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [← taggedSum_right ht n hn]
  suffices h : ∀ P : TaggedPartition T, ‖taggedSum P f‖ ≤ T*c from h _
  intro P
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← partition_length P,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i he
  have ha := Finset.mem_range.mp he
  have h := sub_nonneg.mpr (partition_cell P i ha).2.1
  rw [norm_smul,Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hb _ (partition_tag P i ha)) h

theorem dual_minus (D E : EndBlock U) :
    observableDual (D-E) = observableDual D - observableDual E := by
  apply eq_sub_iff_add_eq.mpr
  rw [← dual_add,sub_add_cancel]

theorem duhamel {G H : EndBlock U} (hg : IsGKLS G) (hh : IsGKLS H)
    {T c : ℝ} (ht : 0 ≤ T) (f : Block U)
    (hb : ∀ s ∈ Set.Icc 0 T, ‖observableDual (G-H) (flowDual G s f)‖ ≤ c) :
    ‖flowDual G T f - flowDual H T f‖ ≤ T*c := by
  let D := (observableDual H).toContinuousLinearMap
  let E := (observableDual G).toContinuousLinearMap
  have hx := stopped_hasIntegral D E (ContinuousLinearMap.id ℝ (Block U)) (D-E)
    (fun x => show D x = E x + (D x - E x) by abel) ht f
  have hz := integral_bound (c := c) ht hx
  simp only [ContinuousLinearMap.id_apply] at hz
  rw [norm_sub_rev,flowDual_eq_exp G hg,flowDual_eq_exp H hh,← flow_apply _ _ ht,
      ← flow_apply (observableDual G) _ ht]
  apply hz
  intro s hs
  have hp := hb s hs
  rw [dual_minus,LinearMap.sub_apply,flowDual_eq_exp G hg] at hp
  rw [show evolveAt E s f = EntryFlow.flow (observableDual G) s f from
    flow_apply _ _ hs.1 _,show D = (observableDual H).toContinuousLinearMap from rfl,
    flow_apply _ _ (sub_nonneg.mpr hs.2)]
  exact (flow_contraction H hh _ (sub_nonneg.mpr hs.2) _).trans ((norm_sub_rev _ _).le.trans hp)

end
end IsingStability.Stopped.Cover


/-! ## Block32Window -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {T q t : ℝ}

theorem window {R : ℝ → ℝ → Prop}
    (ht : 0 < T) (hq : 0 ≤ q) (h₀ : ∀ s, 0 ≤ s → R s 1)
    (hs : ∀ s u, 0 ≤ s → 0 ≤ u → (∀ z ∈ Set.Icc 0 T, R (s+z) u) → R (s+T) (q*u)) :
    ∀ n : ℕ, ∀ s, (n:ℝ)*T ≤ s → R s (q^n) := by
  intro n
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    intro s h
    rw [Nat.cast_succ,add_mul,one_mul] at h
    have h1 : (n:ℝ)*T ≤ s-T := le_sub_iff_add_le.mpr h
    rw [pow_succ',← sub_add_cancel s T]
    exact hs (s-T) _ ((by positivity : 0 ≤ (n:ℝ)*T).trans h1) (pow_nonneg hq n)
      (fun z hz => ih _ (h1.trans (le_add_of_nonneg_right hz.1)))

theorem floor_rate (_ht : 0 < T) (hq : 0 < q) (hq' : q < 1) (_hp : 0 ≤ t) :
    q^⌊t/T⌋₊ ≤ (1/q) * Real.exp (-(-Real.log q / T)*t) := by
  have hl := Real.log_neg hq hq'
  have h : t/T ≤ (⌊t/T⌋₊:ℝ) + 1 := (Nat.lt_floor_add_one (t/T)).le
  have hm := mul_le_mul_of_nonpos_right h hl.le
  rw [show q^⌊t/T⌋₊ = Real.exp ((⌊t/T⌋₊:ℝ)*Real.log q) by
        rw [Real.exp_natCast_mul,Real.exp_log hq],
      show 1/q = Real.exp (-Real.log q) by rw [Real.exp_neg,Real.exp_log hq,one_div], ← Real.exp_add, Real.exp_le_exp]
  rw [show -(-Real.log q / T)*t = t/T * Real.log q by ring]
  linarith

end
end IsingStability.Stopped.Cover


/-! ## Block32Near -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]

variable {u : ℝ} {f : Block (Spin V)}
def Near (D : V → EndBlock (Spin V)) (f : Block (Spin V)) (u : ℝ) : Prop :=
  ∀ i : V, ∃ g, observableDual (D i) g = g ∧ ‖f - g‖ ≤ u

theorem initial (D : V → EndBlock (Spin V)) (hu : ‖f‖ ≤ u) : Near D f u :=
  fun _ => ⟨0,map_zero _,by simpa only [sub_zero] using hu⟩

theorem uniform_close {D : V → EndBlock (Spin V)}
    (hb : ∀ i M, observableDual (D i) M = M → ∀ z, spinAd i z M = M)
    (hn : Near D f u) : Close f u := by
  intro i
  obtain ⟨g,hg,he⟩ := hn i
  exact ⟨g,hb i g hg,he⟩

end
end IsingStability.Stopped.Cover


/-! ## Block32Local -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Type} [Fintype A] {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem difference_bound (hc : LocalCover R P D E F a r T B S) (har : a ≤ r)
    {f : Block (Spin V)} {u : ℝ} (hu : 0 ≤ u) (hf : Close f u) (j : V) :
    ‖observableDual (E j - D j) f‖ ≤ 3/2 * r * traceSize (E j - D j) * u := by
  obtain ⟨G,hg,he⟩ := hc.newSite j
  obtain ⟨H,hh,hd⟩ := hc.refSite j
  rw [he,hd]
  refine supported (R j) hu hf _ ((hc.size j).trans har) ?_ ?_
  · intro M
    rw [dual_minus, LinearMap.sub_apply]
    exact dual_diff (onSupport_gkls _ hh) (onSupport_gkls _ hg) M
  · intro M
    rw [dual_minus, LinearMap.sub_apply, perturb_average_zero _ _ hg,
      perturb_average_zero _ _ hh, sub_zero]

theorem extra_bound (hc : LocalCover R P D E F a r T B S)
    {f : Block (Spin V)} {u : ℝ} (hu : 0 ≤ u) (hf : Close f u) (j : A) :
    ‖observableDual (F j) f‖ ≤ 3/2 * r * traceSize (F j) * u := by
  obtain ⟨G,hg,he⟩ := hc.extra j
  rw [he]
  exact supported (P j) hu hf _ (hc.locality j)
    (dual_size (observableDual_trace _ (onSupport_gkls _ hg))) (perturb_average_zero _ _ hg)

theorem reference_gkls (hc : LocalCover R P D E F a r T B S) (i : V) :
    IsGKLS (D i) := by
  obtain ⟨H,hh,hd⟩ := hc.refSite i
  rw [hd]
  exact onSupport_gkls _ hh

end
end IsingStability.Stopped.Cover


/-! ## Block32Step -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Type} [Fintype A] {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

def Half (D Q : V → EndBlock (Spin V)) (T : ℝ) : Prop :=
  ∀ i, (∀ f z, spinAd i z (observableDual (Q i) f) = observableDual (Q i) f) ∧
    (∀ g, observableDual (Q i) (observableDual (Q i) g) = observableDual (Q i) g) ∧
    ∀ K, IsGKLS K → Commute (D i) K → ∀ f g, observableDual (Q i) g = g →
      ‖flowDual (D i+K) T f - observableDual (Q i) (flowDual (D i+K) T f)‖ ≤ 1/2 * ‖f-g‖

theorem projections (hc : LocalCover R P D E F a r T B S) (ht : 0 ≤ T) :
    ∃ Q, Half D Q T := by
  choose Q hQ using hc.relax
  exact ⟨Q,fun i => ready_near (reference_gkls hc i) ht (hc.bulk i) (hQ i).1 (hQ i).2.1⟩

def load (a r : ℕ) (T S : ℝ) := 3/2*T*(a:ℝ)*r*S

theorem one_step (hc : LocalCover R P D E F a r T B S) (har : a ≤ r) (hs : 0 ≤ S)
    (ht : 0 ≤ T) {Q : V → EndBlock (Spin V)} (hq : Half D Q T)
    {u : ℝ} (hu : 0 ≤ u) (f : Block (Spin V)) (h0 : Near Q f u)
    (hf : ∀ s ∈ Set.Icc 0 T, Near Q (flowDual ((∑ j, E j) + ∑ j, F j) s f) u) :
    Near Q (flowDual ((∑ j, E j) + ∑ j, F j) T f) ((1/2+load a r T S)*u) := by
  let G := (∑ j, E j) + ∑ j, F j
  have hclose (s : ℝ) (he : s ∈ Set.Icc 0 T) : Close (flowDual G s f) u := by
    refine uniform_close ?_ (hf s he)
    intro j M hM z
    have h := (hq j).1 M z
    rwa [hM] at h
  intro i
  obtain ⟨K,hk,hcK,hk'⟩ := comparison_with hc har hs (by norm_num : (0:ℝ) ≤ 3/2) i
  have hd := duhamel hc.target_gkls ((reference_gkls hc i).add hk) ht f
    (fun s he => hk' _ u hu (difference_bound hc har hu (hclose s he))
      (extra_bound hc hu (hclose s he)))
  obtain ⟨g,hg,hfg⟩ := h0 i
  let w := flowDual (D i+K) T f
  have hv := (hq i).2.2 K hk hcK f g hg
  refine ⟨observableDual (Q i) w,(hq i).2.1 w,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
  exact (add_le_add hd (hv.trans (mul_le_mul_of_nonneg_left hfg (by norm_num)))).trans_eq
    (by unfold load;ring)

end
end IsingStability.Stopped.Cover


/-! ## Block32Tail -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Type} [Fintype A] {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem tail (hc : LocalCover R P D E F a r T B S) (har : a ≤ r) (hs : 0 ≤ S)
    (ht : 0 < T) {q : ℝ} (hq : 0 < q) (hm : 1/2 + load a r T S ≤ q)
    {f : Block (Spin V)} (h₁ : ‖f‖ ≤ 1) (n : ℕ) (s : ℝ) (he : (n:ℝ)*T ≤ s) :
    Close (flowDual ((∑ j, E j) + ∑ j, F j) s f) (q^n) := by
  let G := (∑ j, E j) + ∑ j, F j
  have hg : IsGKLS G := hc.target_gkls
  obtain ⟨Q,hQ⟩ := projections hc ht.le
  apply uniform_close (D := Q)
  · intro j M hj z
    have h := (hQ j).1 M z
    rwa [hj] at h
  refine window (R := fun t u => Near Q (flowDual G t f) u) ht hq.le ?_ ?_ n s he
  · intro t h
    apply initial
    rw [flowDual_eq_exp G hg]
    exact (flow_contraction G hg t h f).trans h₁
  intro t u _ hu h
  have hx := h 0 (Set.left_mem_Icc.mpr ht.le)
  rw [add_zero] at hx
  have hy (z : ℝ) (hz : z ∈ Set.Icc 0 T) : Near Q (flowDual G z (flowDual G t f)) u := by
    rw [← flowDual_add G hg,add_comm z]
    exact h z hz
  rw [add_comm t,flowDual_add G hg]
  intro i
  obtain ⟨g,hg',ha⟩ := one_step hc har hs ht.le hQ hu _ hx hy i
  exact ⟨g,hg',ha.trans (mul_le_mul_of_nonneg_right hm hu)⟩

end
end IsingStability.Stopped.Cover


/-! ## Block32Mix -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Type} [Fintype A] {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}

theorem pair_bound {G : EndBlock (Spin V)} (hg : IsGKLS G)
    {t u : ℝ} (hu : 0 ≤ u) (hc : ∀ f, ‖f‖ ≤ 1 → Close (flowDual G t f) u)
    (ρ σ : Block (Spin V)) (hρ : IsState ρ) (hσ : IsState σ) :
    traceNorm (EntryFlow.flow G t ρ - EntryFlow.flow G t σ) ≤ 3 * Fintype.card V * u := by
  apply traceNorm_le
  intro f hf
  rw [Matrix.sub_mul,map_sub,trace_flow_dual_real G hg,trace_flow_dual_real G hg,
    ← map_sub,← Matrix.sub_mul]
  let w := flowDual G t f
  have he : matrixTrace _ ((ρ-σ) * (normalizedSpinTrace w • (1 : Block (Spin V)))) = 0 := by
    rw [Matrix.mul_smul,Matrix.mul_one,matrixTrace_csmul,map_sub,hρ.2,hσ.2,sub_self,smul_zero]
  have ht := traceNorm_test_opNorm (ρ-σ) (w - normalizedSpinTrace w • 1)
  rw [Matrix.mul_sub,map_sub,he,sub_zero] at ht
  exact ht.trans ((mul_le_mul (scalar (hc f hf)) (state_distance_le_two ρ σ hρ hσ)
    (traceNorm_nonneg _) (by positivity)).trans_eq (by ring))

theorem mixing [Nonempty V] (hc : LocalCover R P D E F a r T B S)
    (har : a ≤ r) (hs : 0 ≤ S) (ht : 0 < T)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hm : 1/2 + load a r T S ≤ q) :
    ExponentialMixing ((∑ j, E j) + ∑ j, F j)
      (3/q * Fintype.card V) (-Real.log q/T) := by
  refine mixing_of_pair _ hc.target_gkls _ _
    (div_pos (neg_pos.mpr (Real.log_neg hq hq')) ht) ?_
  intro t h ρ σ hρ hσ
  have hx := sub_nonneg.mp (step_remainder T ht t h).1
  refine (pair_bound hc.target_gkls (pow_nonneg hq.le ⌊t/T⌋₊)
    (fun _ hf => tail hc har hs ht hq hm hf _ t hx) ρ σ hρ hσ).trans ?_
  exact (mul_le_mul_of_nonneg_left (floor_rate ht hq hq' h) (by positivity :
    (0:ℝ) ≤ 3 * Fintype.card V)).trans_eq (by ring)

end
end IsingStability.Stopped.Cover


/-! ## Block32Contract -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator

theorem margin {a r : ℕ} {T S : ℝ} (ht : 0 ≤ T) (hs : 0 ≤ S) :
    load a r T S ≤ 4*T*(a:ℝ)*r*S := by
  unfold load
  gcongr
  norm_num

theorem original_margin {a r : ℕ} {T S : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hs : 0 ≤ S) :
    load a r T S ≤ 4*T*(a:ℝ)^2*r*S := by
  refine (margin ht hs).trans ?_
  have h : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h' : (a:ℝ) ≤ (a:ℝ)^2 := by nlinarith
  gcongr

theorem improved :
  ∀ (a r : ℕ) (T B S Δ : ℝ), 0 < a → a ≤ r → 0 < T → 0 ≤ B → 0 ≤ S → 0 < Δ →
    load a r T S ≤ 1/2 - Δ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : Type) [Fintype A]
      (R : V → V → Prop) [∀ i, DecidablePred (R i)]
      (P : A → V → Prop) [∀ j, DecidablePred (P j)]
      (D E : V → EndBlock (Spin V)) (F : A → EndBlock (Spin V)),
       LocalCover R P D E F a r T B S →
       ExponentialMixing ((∑ i, E i) + ∑ j, F j) (C * Fintype.card V) c := by
  intro a r T B S Δ _ har ht _ hs hδ hx
  have hn : 0 ≤ load a r T S := by unfold load;positivity
  have hq : 0 < 1-Δ := by linarith
  have hl : 1-Δ < 1 := sub_lt_self _ hδ
  refine ⟨3/(1-Δ),-Real.log (1-Δ)/T,by positivity,
    div_pos (neg_pos.mpr (Real.log_neg hq hl)) ht,?_⟩
  intro V _ _ _ A _ R _ P _ D E F hc
  exact mixing hc har hs ht hq hl (by linarith)

theorem mrsct : MRSCTInput := by
  intro a r T B S Δ ha hr ht hb hs hδ hx
  exact improved a r T B S Δ ha hr ht hb hs hδ
    ((original_margin ha ht.le hs).trans hx)

theorem appendix (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : coverCriterion d k J h β ε ν) : CoverMixing d k J h β ε ν :=
  appendix_A2 J h hj mrsct d k β ε ν hb he hn hc

theorem sharp (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : load (2*d+1) (max (2*d+1) k) (coverOptTime d) (coverBudget d J h β ε ν) < 1/2) :
    CoverMixing d k J h β ε ν := by
  let q := 1/2 + load (2*d+1) (max (2*d+1) k) (coverOptTime d) (coverBudget d J h β ε ν)
  have hn' := coverBudget_nonneg d J h β ε ν hj.le hb he hn
  have ht := coverOptTime_pos d
  have hq : 0 < q := by unfold q load; positivity
  have hq' : q < 1 := by unfold q; linarith
  refine ⟨3/q,-Real.log q/coverOptTime d,by positivity,
    div_pos (neg_pos.mpr (Real.log_neg hq hq')) ht,?_⟩
  intro L hl A inst P K instK hK hk hw
  let _ : NeZero L := ⟨by omega⟩
  have hm := mixing (cover_instance P K J h β ε ν hl hb he hK hw hj hn k hk
    (coverOptTime d) ht.le ((coverOptTime_iff d _).mpr le_rfl)) (le_max_left _ _) hn' ht hq hq' le_rfl
  rw [torusSite_card] at hm
  rw [familyGen,Finset.smul_sum]
  exact hm

theorem four (d k : ℕ) (J h β ε ν : ℝ)
    (hj : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε) (hn : 0 ≤ ν)
    (hc : 4*coverOptTime d*(↑(2*d+1):ℝ)*↑(max (2*d+1) k)*coverBudget d J h β ε ν < 1/2) :
    CoverMixing d k J h β ε ν :=
  sharp d k J h β ε ν hj hb he hn
    (lt_of_le_of_lt (margin (coverOptTime_pos d).le (coverBudget_nonneg d J h β ε ν hj.le hb he hn)) hc)

end
end IsingStability.Stopped.Cover


/-! ## lim_volterra -/

set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V]

theorem near_zero_margin {a r : ℕ} {T S : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hs : 0 ≤ S)
    (hp : 4*T*(a:ℝ)^2*r*S < 1/2) :
    1/2 + load a r T S ≤ 3/4 := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hh : (a:ℝ) ≤ (a:ℝ)^2 := by nlinarith
  have hq : 4*T*(a:ℝ)*r*S ≤ 4*T*(a:ℝ)^2*r*S := by gcongr
  unfold load
  linarith

theorem near_volterra {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (n : ℕ) :
    3/2 * (n:ℝ) * (3/4:ℝ)^⌊t/T⌋₊ ≤
      4 * volterraFactor T 0 * n * Real.exp (-volterraRate T 0 * t) := by
  have h₀ : (0:ℝ) < 3/4 := by norm_num
  have h₁ : (3/4:ℝ) < 1 := by norm_num
  have hl := Real.log_le_sub_one_of_pos h₀
  have he : volterraRate T 0 ≤ -Real.log (3/4)/T := by
    unfold volterraRate
    rw [div_le_div_iff₀ (by positivity) hT]
    nlinarith [mul_le_mul_of_nonneg_right hl hT.le]
  have hf : 1 ≤ volterraFactor T 0 := by
    simp only [volterraFactor,zero_mul,sub_zero,add_zero,
      div_self (by norm_num : (1/2:ℝ) ≠ 0),mul_one]
    exact Real.one_le_exp_iff.mpr (by norm_num)
  have hfpos : 0 < volterraFactor T 0 := zero_lt_one.trans_le hf
  refine (mul_le_mul_of_nonneg_left (floor_rate hT h₀ h₁ ht) (by positivity : (0:ℝ) ≤ 3/2 * n)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) ht))
    (Real.exp_pos _).le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) n)]

theorem statewise_zero [Nonempty V] {A : Type} [Fintype A]
    {R : V → V → Prop} [∀ i, DecidablePred (R i)]
    {P : A → V → Prop} [∀ j, DecidablePred (P j)]
    {D E : V → EndBlock (Spin V)} {F : A → EndBlock (Spin V)}
    {a r : ℕ} {T B S : ℝ}
    (hc : LocalCover R P D E F a r T B S) (har : a ≤ r) (hs : 0 ≤ S) (ht : 0 < T)
    (hm : 1/2 + load a r T S ≤ 3/4) :
    VolterraAt ((∑ j, E j) + ∑ j, F j) (Fintype.card V) T 0 := by
  intro σ hσ ρ hρ t h
  let G := (∑ j, E j) + ∑ j, F j
  have hg : IsGKLS G := hc.target_gkls
  have hstat : EntryFlow.flow G t σ = σ := hσ.2 t h
  apply traceNorm_le
  intro f hf
  have h₁ := tail hc har hs ht (by norm_num : (0:ℝ) < 3/4)
    hm hf _ t (sub_nonneg.mp (step_remainder T ht t h).1)
  have hp' : matrixTrace _ ((EntryFlow.flow G t ρ-σ)*f) =
      matrixTrace _ ((ρ-σ) * flowDual G t f) := by
    rw [Matrix.sub_mul,map_sub,Matrix.sub_mul,map_sub,← trace_flow_dual_real G hg,
      ← trace_flow_dual_real G hg,hstat]
  rw [hp']
  let w := flowDual G t f
  have he : matrixTrace _ ((ρ-σ) * (normalizedSpinTrace w • (1 : Block (Spin V)))) = 0 := by
    rw [Matrix.mul_smul,Matrix.mul_one,matrixTrace_csmul,map_sub,hρ.2,hσ.1.2,sub_self,smul_zero]
  have hb := traceNorm_test_opNorm (ρ-σ) (w - normalizedSpinTrace w • 1)
  rw [Matrix.mul_sub,map_sub,he,sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right ((scalar h₁).trans
    (near_volterra ht h _)) (traceNorm_nonneg _))

theorem finite_zero : MRSCTFinite := by
  intro V _ _ _ A _ R _ P _ D E F a r T B S ha har ht _ hs hp hc
  exact ⟨0,le_rfl,by positivity,statewise_zero hc har hs ht (near_zero_margin ha ht.le hs hp)⟩

end
end IsingStability.Stopped.Cover


/-! ## Harris32Witness -/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
namespace Schedule.Origin

/-- Existence of one common-clock realization. There is no torus or limiting probability
in this definition. The time domain is the full nonnegative real half-line. -/
def Realizes (d : ℕ) (J h β : ℝ) (g : Span → ℝ) : Prop :=
  ∃ (W : Type) (_m : MeasurableSpace W) (P : Measure W) (_ : IsProbabilityMeasure P)
    (M : W → Measure (Point d)) (X : W → Spins d),
    PoissonInput P M ∧ (∀ᵐ w ∂P, Harris J h β (M w) (X w)) ∧ g = gapAt P X

theorem physical (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    Realizes d J h β S.latticeGap := by
  refine ⟨Space d, inferInstance, common d, inferInstance, S.points, fun w => S.latticeSpin w.1,
    S.borel_input hd hJ hb, ?_, rfl⟩
  exact (S.good_ae hd hJ hb).mono fun _ he => he.harris

theorem identify (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {g : Span → ℝ} (hg : Realizes d J h β g) :
    g = S.latticeGap := by
  obtain ⟨W, m, P, p, M, X, he, hx, rfl⟩ := hg
  exact funext (he.gap_eq hd hJ hb hx S)

theorem unique (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ) :
    ∃! g, Realizes d J h β g := by
  obtain ⟨S⟩ := schedules hd J h β
  exact ⟨S.latticeGap, physical S hd hJ hb, fun _ hg => identify S hd hJ hb hg⟩

def profile (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ) : Span → ℝ :=
  Classical.choose (unique hd hJ hb h).exists

theorem profile_realized (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ) :
    Realizes d J h β (profile hd hJ hb h) :=
  Classical.choose_spec (unique hd hJ hb h).exists

theorem profile_iff (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ) (g : Span → ℝ) :
    Realizes d J h β g ↔ g = profile hd hJ hb h := by
  refine ⟨fun hg => (unique hd hJ hb h).unique hg (profile_realized hd hJ hb h), ?_⟩
  rintro rfl
  exact profile_realized hd hJ hb h

end Schedule.Origin
end ClockGrid
end
end IsingStability.Stopped

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
namespace Schedule.Origin

variable (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (h : ℝ)

/-- Lemma 6.1 with a disagreement probability defined by existence of a physical
process. No external process, law, isomorphism or transfer premise occurs. -/
theorem lemma61 (t : Span) (R : ℕ) (hr : 1 ≤ R) (L : ℕ) (hl : 2*R+3 ≤ L) :
    profile hd hJ hb h t = uInfinity d J h β t.val ∧
    |uTorus d L (by omega) J h β t.val - profile hd hJ hb h t| ≤ speedTheta d R t.val ∧
    Tendsto (sideGap d J h β t.val) atTop (𝓝 (profile hd hJ hb h t)) := by
  obtain ⟨S⟩ := schedules hd J h β
  rw [identify S hd hJ hb (profile_realized hd hJ hb h)]
  exact S.lemma61_lattice hd hJ hb t R hr L hl

include hd hJ hb in
theorem realized_iff_limit (g : Span → ℝ) :
    Realizes d J h β g ↔ ∀ t, Tendsto (sideGap d J h β t.val) atTop (𝓝 (g t)) := by
  rw [profile_iff hd hJ hb]
  have hg := fun t => (lemma61 hd hJ hb h t 1 le_rfl 5 le_rfl).2.2
  exact ⟨by rintro rfl; exact hg,fun hf => funext fun t => tendsto_nhds_unique (hf t) (hg t)⟩

theorem extra (t : Span) (R L : ℕ) (hl : 2*R+3 ≤ L) :
    |uTorus d L (by omega) J h β t.val - profile hd hJ hb h t| ≤
      (2*(d:ℝ))^R * t.val^(R+1) / ((R+1).factorial:ℝ) := by
  rw [(lemma61 hd hJ hb h t 1 le_rfl 5 le_rfl).1]
  exact fixed_time_extra hd J h β hJ hb t.val t.property R L hl

def atTime (t : ℝ) : ℝ := profile hd hJ hb h ⟨max t 0,le_max_right _ _⟩

/-- The v2 corollary and its converse, for both perturbation conventions. -/
theorem cor62 (κ : ℝ) (hk : 0 ≤ κ) :
    (GapRelaxation (atTime hd hJ hb h) ↔ StableForAllBudgets d J h β κ) ∧
    (GapRelaxation (atTime hd hJ hb h) ↔ FixedRangeMixing d J h β κ) := by
  obtain ⟨S⟩ := schedules hd J h β
  have he : atTime hd hJ hb h = S.originDisagreement := by
    funext t
    exact congrFun (identify S hd hJ hb (profile_realized hd hJ hb h)) ⟨max t 0,le_max_right _ _⟩
  rw [he]
  exact S.cor62_lattice hd hJ hb κ hk

end Schedule.Origin
end ClockGrid
end
end IsingStability.Stopped

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
namespace Schedule.Origin

/-- The physical rule for a single sign on a designated point measure,
with the other sign entirely unconstrained. -/
structure Side (J h β : ℝ) (M : Measure (Point d)) (Y : Spins d) (c : Bool) : Prop where
  start : ∀ z, Y origin c z = c
  hold : ∀ {a b : Span}, a ≤ b → ∀ z, (∀ y ∈ Set.Ioc a b, ∀ u, M {(y,z,u)} = 0) →
    Y b c z = Y a c z
  update : ∀ p : Point d, M {p} ≠ 0 →
    ∃ a : Span, a < p.1 ∧ ∀ y : Span, a ≤ y → y < p.1 →
      Y p.1 c p.2.1 = decide (p.2.2.val ≤ latticeProb J h β p.2.1 (Y y c))

variable {M : Measure (Point d)} {X Y : Spins d} {c : Bool}

theorem side_of (hx : Harris J h β M X) (c : Bool) : Side J h β M X c := by
  refine ⟨hx.start c,fun hab z hn => hx.hold hab z hn c,?_⟩
  intro p hp
  obtain ⟨a,ha,he⟩ := hx.update p hp
  exact ⟨a,ha,fun y hy hy' => he y hy hy' c⟩

theorem both (h₀ : Side J h β M X false) (h₁ : Side J h β M X true) :
    Harris J h β M X := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|_) z
    · exact h₀.start z
    exact h₁.start z
  · rintro a b hab z hn (_|_)
    · exact h₀.hold hab z hn
    exact h₁.hold hab z hn
  intro p hp
  obtain ⟨a,ha,he⟩ := h₀.update p hp
  obtain ⟨b,hb,hf⟩ := h₁.update p hp
  refine ⟨max a b, max_lt ha hb, ?_⟩
  rintro y hy hy' (_|_)
  · exact he y (le_trans (le_max_left _ _) hy) hy'
  exact hf y (le_trans (le_max_right _ _) hy) hy'

def splice (X Y : Spins d) (c : Bool) : Spins d :=
  fun t b => if b = c then Y t b else X t b

theorem spliced (hx : Harris J h β M X) (hy : Side J h β M Y c) :
    Harris J h β M (splice X Y c) := by
  cases c
  · have hz := side_of hx true
    exact both ⟨hy.start,hy.hold,hy.update⟩ ⟨hz.start,hz.hold,hz.update⟩
  have hz := side_of hx false
  exact both ⟨hz.start,hz.hold,hz.update⟩ ⟨hy.start,hy.hold,hy.update⟩

theorem forced (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    [IsProbabilityMeasure μ] {P : Ω → Measure (Point d)} {Z : Ω → Spins d}
    (hp : PoissonInput μ P) (hs : ∀ᵐ w ∂μ, Side J h β (P w) (Z w) c)
    (S : Schedule d J h β) :
    ∀ᵐ w ∂μ, ∀ t, Z w t c = S.spins hd hJ hb (P w) t c := by
  filter_upwards [S.reconstruct hd hJ hb hp,hs] with w hg hz
  have hu := hg.2.2.2.1
  have hx := (hu (S.spins hd hJ hb (P w))).mpr rfl
  have he := (hu _).mp (spliced hx hz)
  intro t
  simpa [splice] using congrArg (fun f : Spins d => f t c) he

end Schedule.Origin
end ClockGrid
end
end IsingStability.Stopped

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
namespace Schedule.Origin

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {X : Ω → Spins d} {Y : Ω' → Spins d}

/-- This tests only one time, one sign and one site. -/
def plusAt (μ : Measure Ω) (X : Ω → Spins d) (t : Span) (c : Bool) :=
  μ.real {w | X w t c 0 = true}

def reversal (X : Ω → Spins d) (t : Span) : Set Ω :=
  {w | ¬ X w t false 0 ≤ X w t true 0}

/-- Exact excess over the signed difference of one-point marginals. -/
theorem correction (t : Span)
    (hx : ∀ c, NullMeasurableSet {w | X w t c 0 = true} μ) :
    gapAt μ X t = plusAt μ X t true - plusAt μ X t false + 2 * μ.real (reversal X t) := by
  let U := {w | X w t true 0 = true}
  let V := {w | X w t false 0 = true}
  have hu : μ.real U = μ.real (U \ V) + μ.real (U ∩ V) := by
    rw [← measureReal_union₀ ((hx true).inter (hx false))
      (show Disjoint (U \ V) (U ∩ V) from Set.disjoint_left.mpr fun _ h k => h.2 k.2).aedisjoint,
      Set.sdiff_union_inter]
  have hv : μ.real V = μ.real (V \ U) + μ.real (U ∩ V) := by
    rw [Set.inter_comm,← measureReal_union₀ ((hx false).inter (hx true))
      (show Disjoint (V \ U) (V ∩ U) from Set.disjoint_left.mpr fun _ h k => h.2 k.2).aedisjoint,
      Set.sdiff_union_inter]
  have he : {w | X w t true 0 ≠ X w t false 0} = (U \ V) ∪ (V \ U) := by
    ext w
    cases a : X w t true 0 <;> cases b : X w t false 0 <;> simp [U,V,a,b]
  have hr : reversal X t = V \ U := by
    ext w
    cases a : X w t true 0 <;> cases b : X w t false 0 <;> simp [U,V,reversal,a,b]
  change μ.real {w | X w t true 0 ≠ X w t false 0} = μ.real U - μ.real V + 2 * μ.real (reversal X t)
  rw [he, hr, measureReal_union₀ ((hx false).diff (hx true))
    (show Disjoint (U \ V) (V \ U) from Set.disjoint_left.mpr fun _ h k => h.2 k.1).aedisjoint]
  linarith only [hu, hv]

theorem ordered_gap (t : Span)
    (hx : ∀ c, NullMeasurableSet {w | X w t c 0 = true} μ)
    (ho : ∀ᵐ w ∂μ, X w t false 0 ≤ X w t true 0) :
    gapAt μ X t = plusAt μ X t true - plusAt μ X t false := by
  have hz : μ (reversal X t) = 0 := ae_iff.mp ho
  rw [correction t hx,measureReal_def, hz, ENNReal.toReal_zero, mul_zero, add_zero]

theorem marginal_criterion (t : Span)
    (hx : ∀ c, NullMeasurableSet {w | X w t c 0 = true} μ)
    (hy : ∀ c, NullMeasurableSet {w | Y w t c 0 = true} ν)
    (ho : ∀ᵐ w ∂μ, X w t false 0 ≤ X w t true 0)
    (hm : ∀ c, plusAt μ X t c = plusAt ν Y t c) :
    gapAt ν Y t = gapAt μ X t ↔ ∀ᵐ w ∂ν, Y w t false 0 ≤ Y w t true 0 := by
  rw [ordered_gap t hx ho,hm,hm]
  refine ⟨fun he => ?_,fun h => ordered_gap t hy h⟩
  have hn : ν.real (reversal Y t) = 0 := by linarith only [he, correction t hy]
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top ν _)).mp hn)

end Schedule.Origin
end ClockGrid
end
end IsingStability.Stopped

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'}
namespace Schedule.Origin

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {X : Ω → Spins d} {Y : Ω' → Spins d}
  {M : Ω → Measure (Point d)} {N : Ω' → Measure (Point d)}
  (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

include hd hJ hb

omit hd hJ hb [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem mark_law {W : Type} [MeasurableSpace W]
    {A : Ω → W} {B : Ω' → W} {f : Ω → Bool} {g : Ω' → Bool} {r : W → Bool}
    (ha : Measurable A) (hb' : Measurable B) (hL : μ.map A = ν.map B)
    (hr : Measurable r) (he : f =ᵐ[μ] r ∘ A) (hf : g =ᵐ[ν] r ∘ B) :
    NullMeasurableSet {w | f w = true} μ ∧
    NullMeasurableSet {w | g w = true} ν ∧
    (μ {w | f w = true}).toReal = (ν {w | g w = true}).toReal := by
  have hm : AEMeasurable f μ := ⟨_,hr.comp ha,he⟩
  have hn : AEMeasurable g ν := ⟨_,hr.comp hb',hf⟩
  refine ⟨nullMeasurableSet_eq_fun hm aemeasurable_const,
    nullMeasurableSet_eq_fun hn aemeasurable_const,?_⟩
  have hw : μ.map f = ν.map g := by
    rw [Measure.map_congr he,Measure.map_congr hf,← Measure.map_map hr ha,
      ← Measure.map_map hr hb',hL]
  have heq := congrArg (fun m : Measure Bool => m {true}) hw
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton true),
    Measure.map_apply_of_aemeasurable hn (measurableSet_singleton true)] at heq
  exact congrArg ENNReal.toReal heq

set_option maxHeartbeats 1800000 in
theorem side_law (hp : PoissonInput μ M) (hq : PoissonInput ν N) (c : Bool)
    (hx : ∀ᵐ w ∂μ, Side J h β (M w) (X w) c)
    (hy : ∀ᵐ w ∂ν, Side J h β (N w) (Y w) c) (t : Span) :
    NullMeasurableSet {w | X w t c 0 = true} μ ∧
    NullMeasurableSet {w | Y w t c 0 = true} ν ∧
    plusAt μ X t c = plusAt ν Y t c := by
  obtain ⟨S⟩ := schedules hd J h β
  let g := fun p => S.spins hd hJ hb p t c 0
  have hg : Measurable g := by
    intro A _
    have ht : Measurable (fun p : Measure (Point d) => (t,p)) := measurable_const.prodMk measurable_id
    exact ht (S.heatHistory_event hd hJ hb (innerRadius 0) (fun w => w.2 c (innerSite 0) ∈ A))
  have he : (fun w => X w t c 0) =ᵐ[μ] g ∘ M := by
    filter_upwards [forced (Z := X) (c := c) hd hJ hb hp hx S] with w hw
    exact congrFun (hw t) 0
  have hf : (fun w => Y w t c 0) =ᵐ[ν] g ∘ N := by
    filter_upwards [forced (Z := Y) (c := c) hd hJ hb hq hy S] with w hw
    exact congrFun (hw t) 0
  unfold plusAt Measure.real
  exact mark_law (μ := μ) (ν := ν) (A := M) (B := N)
    (f := fun w => X w t c 0) (g := fun w => Y w t c 0) (r := g)
    hp.1 hq.1 (PoissonInput.law hd hp hq) hg he hf

theorem origin_order (hp : PoissonInput μ M) (hx : ∀ᵐ w ∂μ, Harris J h β (M w) (X w)) :
    ∀ᵐ w ∂μ, ∀ t, X w t false ≤ X w t true := by
  obtain ⟨S⟩ := schedules hd J h β
  filter_upwards [S.reconstruct hd hJ hb hp,hx] with w hg hy
  rw [(hg.2.2.2.1 _).mp hy]
  exact hg.2.2.2.2

/-- Even separately realized signs suffice if they are ordered at the observation.
No joint-clock, temporal or cross-site comparison of the two drivers is needed. -/
theorem separate (P : Bool → Ω → Measure (Point d)) (hp : ∀ c, PoissonInput μ (P c))
    (hx : ∀ c, ∀ᵐ w ∂μ, Side J h β (P c w) (X w) c) (t : Span) :
    gapAt μ X t = profile hd hJ hb h t ↔ ∀ᵐ w ∂μ, X w t false 0 ≤ X w t true 0 := by
  obtain ⟨W,m,Q,q,N,Y,hq,hy,he⟩ := profile_realized hd hJ hb h
  have hh := fun c => side_law hd hJ hb hq (hp c) c
    (hy.mono fun _ hg => side_of hg c) (hx c) t
  rw [he]
  exact marginal_criterion t (fun c => (hh c).1) (fun c => (hh c).2.1)
    ((origin_order hd hJ hb hq hy).mono fun _ hz => hz t 0) (fun c => (hh c).2.2)

end Schedule.Origin
end ClockGrid
end
end IsingStability.Stopped
