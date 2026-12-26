import BDPinning
import EntropyForm

/-! # Transferring the finite-volume LSI by pinning the exterior -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

section
variable {U : Type} [Fintype U] [DecidableEq U]

def flipSquare (F : Spin U → ℝ) (x : Spin U) : ℝ :=
  ∑ i, (F (fullFlip i x) - F x)^2

def LawLSI (p : Spin U → ℝ) (γ : ℝ) : Prop :=
  ∀ F : Spin U → ℝ, γ*((∑ x, p x * (F x ^2 * Real.log (F x ^2))) -
    (∑ x,p x * F x ^2)*Real.log (∑ x,p x * F x ^2)) ≤ ∑ x,p x * flipSquare F x
end

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem flipSquare_restrict (F : Spin ↥I → ℝ) (x : Spin ↥(bdAll d L)) :
    flipSquare (fun z => F (bdRestrict I z)) x = flipSquare F (bdRestrict I x) := by
  let g : ↥I → ↥(bdAll d L) := fun i => ⟨i.val,Finset.mem_univ _⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun i : ↥(bdAll d L) => i.val) h)
  unfold flipSquare
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g)) ?_, Finset.sum_image hg.injOn]
  · apply Finset.sum_congr rfl
    intro i _
    have he : bdRestrict I (fullFlip (g i) x) = fullFlip i (bdRestrict I x) := by
      funext k
      change (Function.update x (g i) _ (g k)) = Function.update (bdRestrict I x) i _ k
      by_cases hki : k = i
      · subst k
        rw [Function.update_self,Function.update_self]
        rfl
      rw [Function.update_of_ne (hg.ne hki),Function.update_of_ne hki]
      rfl
    simp only [he]
  intro j _ hj
  have he : bdRestrict I (fullFlip j x) = bdRestrict I x := by
    funext k
    have hk : g k ≠ j := fun hk => hj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩)
    exact Function.update_of_ne hk _ _
  simp [he]

theorem bdPin_transfer (hJ : 0 ≤ J) (γ : ℝ) (hp : ∀ n, LawLSI (bdPinLaw J h β I τ n) γ) :
    FrozenLSI J h β I τ γ := by
  intro F hF
  have hm := bdPin_expectation J h β I τ hJ (fun y => F y ^2)
  rw [hF] at hm
  have hf := bdPin_expectation J h β I τ hJ (fun y => F y ^2 * Real.log (F y ^2))
  have hd := bdPin_expectation J h β I τ hJ (flipSquare F)
  have hle := le_of_tendsto_of_tendsto ((hf.sub (hm.mul (hm.log one_ne_zero))).const_mul γ)
      hd (.of_forall fun n => by
        have he := hp n (fun x => F (bdRestrict I x))
        simp only [flipSquare_restrict] at he
        exact he)
  rw [Real.log_one,mul_zero,sub_zero] at hle
  unfold flatFlipForm
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ)≠0)]
  simpa only [flipSquare, Finset.mul_sum, frozenEnt] using hle

end
end IsingStability.Stopped

