import DephasingSite
import DephasingLoad
import TaggedBarrier
import TaggedMaps

/-!
# The summed dephasing inequality, with its exponential kernel

The finite sum is taken at the level of slopes so that the input
observable of every commutator is the same. The scalar estimate then
uses the integrating factor normalized to one at the terminal time.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem backward_sum {V : Type} [Fintype V] (f : V → ℝ → ℝ) (b : V → ℝ) (t : ℝ)
    (hb : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f i t - f i (t-r) ≤ r * (b i + η)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∑ i, f i t) - (∑ i, f i (t-r)) ≤ r * ((∑ i, b i) + η) := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n+1 := by unfold n; positivity
  have hd := div_pos hη hn
  filter_upwards [eventually_all.mpr (fun i => hb i _ hd), eventually_mem_nhdsWithin]
    with r hr hp
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun i _ => hr i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (le_of_lt (show 0 < r from hp))
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
    (mul_div_cancel₀ _ hn.ne')

theorem damped_forcing (α T : ℝ) (hT : 0 ≤ T) (f q : ℝ → ℝ) (c : ℝ)
    (hf : Continuous f) (hq : Continuous q)
    (hb : ∀ t, ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f t - f (t-r) ≤ r * (c * q t - α * f t + η)) :
    f T ≤ Real.exp (-α*T) * f 0 +
      c * taggedIntegral T (fun s => Real.exp (-α*(T-s)) * q s) := by
  have hw := decayKernel_cont α T
  have hmain := backward_tagged T hT (fun s => decayKernel α T s * f s)
    (fun s => decayKernel α T s * (c * q s)) (hw.mul hf) (hw.mul (continuous_const.mul hq))
    (fun t _ _ => damped_weight α T t f _ (hb t))
  have hi := (continuous_hasTaggedIntegral _ (hw.mul hq) T hT).map
    (c • ContinuousLinearMap.id ℝ ℝ)
  change HasTaggedIntegral T (fun s => c * (decayKernel α T s * q s))
    (c * taggedIntegral T (fun s => decayKernel α T s * q s)) at hi
  simp only [mul_left_comm (decayKernel α T _) c, hi.integral_eq hT] at hmain
  simpa only [decayKernel, sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] using hmain

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (H : ℝ) (hload : WeightBound P (perturbWeight P K) H)
    (O : Block (Spin (TorusSite d L)))

include hL hJ hb hk he hK hload in
theorem dephasing_total_increment (t η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), totalZ Y - totalZ (EntryFlow.flow D (t-r) O) ≤
      r * (ε * H * totalQ Y - dephasingRate d J h β κ * totalZ Y + η) := by
  intro D Y
  have hs := backward_sum (fun i u => fullZ i (EntryFlow.flow D u O))
    (fun i => ‖spinDefect D i true Y‖ - dephasingRate d J h β κ * fullZ i Y) t
    (fun i => dephasing_increment J h β κ ε P K s hL hJ hb hk he hK i O t) η hη
  filter_upwards [hs, eventually_mem_nhdsWithin] with r hr hp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub
    (dephasing_load J h β κ ε P K s he hK H hload Y) le_rfl) le_rfl)
    (le_of_lt (show 0 < r from hp)))

include hL hJ hb hk he hK hload in
theorem dephasing_weighted (T : ℝ) (hT : 0 ≤ T) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
      ε * H * taggedIntegral T (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O)) := by
  intro D α
  have hu := damped_forcing α T hT _ _ (ε * H) (flow_totalZ_cont O D) (flow_totalQ_cont O D)
    (dephasing_total_increment J h β κ ε P K s hL hJ hb hk he hK H hload O)
  rwa [entryFlow_at_zero] at hu

end
end IsingStability.Stopped
