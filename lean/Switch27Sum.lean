import Switch27Count

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {V L : Type} [DecidableEq L] {p q : L → V} {H E T A B : Finset L}
  {a b : V} {S : V → Prop} {t : ℝ} {e : L}

/-- Simon–Lieb switching inequality for labelled edges with arbitrary multiplicity.
No division by the edge activity is needed. -/
theorem switch_le (ht : 0 ≤ t) (ha : S a) (hb : ¬ S b) (he : E ⊆ H)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    Z p q t H a b * Z p q t E a a ≤
      ∑ e ∈ T, t * Z p q t E a (p e) * Z p q t H (q e) b := by
  let s := sector p q H a b ×ˢ sector p q E a a
  let r := fun e => sector p q H (q e) b ×ˢ sector p q E a (p e)
  let w := fun x : Finset L × Finset L => t ^ x.1.card * t ^ x.2.card
  let z := fun y => t * w y
  let f := fun e (x : Finset L × Finset L) => switchPair p q E a e x.1 x.2
  have h : ∑ x ∈ s, w x ≤ ∑ e ∈ T, ∑ y ∈ r e, z y := by
    apply sum_labelled T s r w z f (recoverPair p q E a)
    · intro y
      unfold z w
      positivity
    intro x hX
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hX
    obtain ⟨i,hi'⟩ := exit_exists ha hb hi hx hA hB
    exact ⟨i,hi'.1,switch_mem he hi' hA hB,switch_recover hi',switch_weight hi' t⟩
  have hl : ∑ x ∈ s, w x = Z p q t H a b * Z p q t E a a := by
    rw [Z,Z,Finset.sum_mul_sum]
    exact Finset.sum_product _ _ w
  have hr (e : L) : ∑ y ∈ r e, z y = t * Z p q t E a (p e) * Z p q t H (q e) b := by
    rw [mul_assoc,mul_comm (Z p q t E a (p e)),Z,Z,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_product _ _ z
  simpa only [hl,hr] using h

end Susc.Free.SL
end
end IsingStability.Stopped
