import Wing30Pin

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I A : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

theorem event_iff (hs : A ⊆ I) (a : Spin ↥A) (x : Spin (TorusSite d L)) :
    (view A x = a ∧ ∀ i, i ∉ I → x i = τ i) ↔
    ∀ i, i ∉ I \ A → x i = fill A τ a i := by
  constructor
  · rintro ⟨hx,ht⟩ i hi
    by_cases ha : i ∈ A
    · change x i = supportPatch _ _ _ _
      rw [supportPatch_pos _ _ _ _ ha]
      exact congrFun hx ⟨i,ha⟩
    rw [fill_out _ _ _ _ ha]
    exact ht i fun h => hi (Finset.mem_sdiff.mpr ⟨h,ha⟩)
  intro he
  constructor
  · funext i
    have h := he i.val (fun h => (Finset.mem_sdiff.mp h).2 i.property)
    exact h.trans (supportPatch_pos _ _ _ _ i.property)
  intro i hi
  exact (he i (fun h => hi (Finset.mem_sdiff.mp h).1)).trans
    (fill_out _ _ _ _ fun ha => hi (hs ha))

theorem pin_factor (hs : A ⊆ I) (a : Spin ↥A) (x : Spin (TorusSite d L)) :
    (if view A x = a then pin J h β I τ x else 0) =
    (frozenPartition J h β (I \ A) (fill A τ a) / frozenPartition J h β I τ) *
      pin J h β (I \ A) (fill A τ a) x := by
  unfold pin
  simp only [← ite_and,← event_iff I A τ hs]
  split
  · have h₁ := (frozenPartition_pos J h β (I \ A) (fill A τ a)).ne'
    field_simp
  rw [mul_zero]

theorem mass_ratio (hs : A ⊆ I) (a : Spin ↥A) :
    Ent.mass (pin J h β I τ) (view A) a =
    frozenPartition J h β (I \ A) (fill A τ a) / frozenPartition J h β I τ := by
  unfold Ent.mass
  simp_rw [pin_factor J h β I A τ hs]
  rw [← Finset.mul_sum,pin_one,mul_one]

theorem mass_positive (hs : A ⊆ I) (a : Spin ↥A) :
    0 < Ent.mass (pin J h β I τ) (view A) a := by
  rw [mass_ratio J h β I A τ hs]
  exact div_pos (frozenPartition_pos _ _ _ _ _) (frozenPartition_pos _ _ _ _ _)

theorem pin_cond (hs : A ⊆ I) (a : Spin ↥A) :
    Ent.cond (pin J h β I τ) (view A) a = pin J h β (I \ A) (fill A τ a) := by
  funext x
  rw [Ent.cond,pin_factor J h β I A τ hs,← mass_ratio J h β I A τ hs,
    mul_div_cancel_left₀ _ (mass_positive J h β I A τ hs a).ne']

end
end IsingStability.Stopped.Wing
