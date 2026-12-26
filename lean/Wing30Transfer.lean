import Wing30Step

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem pin_H (F : Spin ↥I → ℝ) (hF : ∑ y, frozenGibbs J h β I τ y * F y ^ 2 = 1) :
    Ent.H (pin J h β I τ) (fun x => F (view I x) ^ 2) =
      frozenEnt J h β I τ (fun y => F y ^ 2) := by
  simp only [Ent.H,pin_eval,view_fill,hF,Real.log_one,mul_zero,sub_zero,frozenEnt]

theorem pin_grad (F : Spin ↥I → ℝ) :
    ∑ i ∈ I, grad (pin J h β I τ) (fun x => F (view I x)) i =
      2 * flatFlipForm J h β I τ F := by
  unfold flatFlipForm
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Finset.sum_comm (s := Finset.univ),
    ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold grad
  rw [pin_eval]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [view_fill,show fullFlip i.val (fill I τ y) = fill I τ (fullFlip i y) from
    (frozenPatch_flip I τ i y).symm,view_fill]

theorem transfer {C : ℝ} (hc : 0 < C) (hP : Geo.P (Test J h β) I C) :
    FrozenLSI J h β I τ C⁻¹ := by
  intro F hF
  have he := hP _ _ ⟨τ,fun x => F (view I x),rfl,rfl⟩
  rw [pin_H J h β I τ F hF,pin_grad] at he
  exact (inv_mul_le_iff₀ hc).mpr he

end
end IsingStability.Stopped.Wing
