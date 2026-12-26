import Wing30Condition
import Wing30Atoms

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ z : Spin (TorusSite d L))
   (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
include hl hJ hb
theorem one_floor {i : TorusSite d L} (hi : i ∈ I) :
    rateFloor d J h β ≤ one (pin J h β I τ) z i := by
  let w : Spin ↥I := view I z
  let a : ↥I := ⟨i,hi⟩
  have h₁ := frozenPinned_floor J h β I τ hl hJ hb w {a}
  rw [Finset.card_singleton,pow_one] at h₁
  unfold one
  rw [pin_eval]
  apply le_trans h₁
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro y _
  have he : fill I τ y i = y a := supportPatch_pos _ _ _ _ hi
  simp [frozenPinned,hit,he,show w a = z i from rfl]

theorem terminal_atom {n : ℕ} (hn : I.card ≤ n) (x : Spin (TorusSite d L)) :
    if (∀ i, i ∉ I → x i = τ i) then rateFloor d J h β ^ n ≤ pin J h β I τ x
      else pin J h β I τ x = 0 := by
  split
  · rename_i he
    have hx : pin J h β I τ x = frozenGibbs J h β I τ (view I x) := by
      have h0 := pin_fill J h β I τ (view I x)
      rwa [fill_view I he] at h0
    rw [hx]
    apply le_trans _ (frozenGibbs_floor J h β I τ hl hJ hb _)
    have hu : rateFloor d J h β ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact pow_le_pow_of_le_one (rateFloor_pos _ _ _ _).le hu hn
  · rename_i he
    exact ite_eq_right he

theorem two_floor {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    rateFloor d J h β ^ 2 ≤ two (pin J h β I τ) z i j := by
  let p := pin J h β I τ
  have h₁ := one_floor J h β I τ z hl hJ hb hj
  have h₂ := one_floor J h β (I \ {j}) (fill {j} τ (view {j} z)) z hl hJ hb
    (Finset.mem_sdiff.mpr ⟨hi,by simpa using hne⟩)
  rw [← pin_cond J h β I {j} τ (Finset.singleton_subset_iff.mpr hj)] at h₂
  have hm : after p z ∅ = p := by
    funext x
    simp [after,Ent.cond,Ent.mass,view_iff,show ∑ i, p i = 1 from pin_one _ _ _ _ _]
  have h₃ := prob_double p z ∅ i j (pin_nn _ _ _ _ _)
  rw [prob_insert p z _ i (pin_nn _ _ _ _ _),prob_insert p z ∅ j (pin_nn _ _ _ _ _),
    prob_empty p z (pin_one _ _ _ _ _),one_mul,one_mul,hm] at h₃
  rw [pow_two]
  exact (mul_le_mul h₁ h₂ (rateFloor_pos _ _ _ _).le
    ((rateFloor_pos _ _ _ _).le.trans h₁)).trans_eq h₃

end
end IsingStability.Stopped.Wing
