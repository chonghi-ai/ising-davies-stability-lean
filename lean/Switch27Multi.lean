import Switch27Sum

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {V L : Type} [DecidableEq L] {p q : L → V} {H E T A B : Finset L}
  {a b : V} {S : V → Prop} {t : ℝ} {e : L}

/-- The full monomial exponent, indexed by bond *labels*. -/
def powers (A B : Finset L) (i : L) : ℕ :=
  (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0)

def restore (e : L) (m : L → ℕ) (i : L) := m i + if i = e then 1 else 0

theorem switch_powers (h : Exit p q E T a A B e) :
    let Y := switchPair p q E a e A B
    powers A B = restore e (powers Y.1 Y.2) := by
  let P := route p q (singles E A B) a (p e)
  have hs : P ⊆ A ∆ B := (exit_route h).1
  have hn : e ∉ P := (exit_route h).2.2.1
  change powers A B = restore e (powers ((A ∆ P).erase e) (B ∆ P))
  funext i
  by_cases hi : i = e
  · subst i
    simp [restore,powers,h.2.1,hn,Finset.mem_symmDiff,add_comm]
  by_cases hp : i ∈ P
  · rcases Finset.mem_symmDiff.mp (hs hp) with (⟨ha,hb⟩|⟨hb,ha⟩) <;>
      simp [restore,powers,hi,hp,ha,hb,Finset.mem_symmDiff]
  simp [restore,powers,hi,hp,Finset.mem_symmDiff]

theorem switch_functional (F : (L → ℕ) → ℝ) (hf : ∀ m, 0 ≤ F m)
    (ha : S a) (hb : ¬ S b) (he : E ⊆ H)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    (∑ A ∈ sector p q H a b, ∑ B ∈ sector p q E a a, F (powers A B)) ≤
      ∑ e ∈ T, ∑ A ∈ sector p q H (q e) b, ∑ B ∈ sector p q E a (p e),
        F (restore e (powers A B)) := by
  let s := sector p q H a b ×ˢ sector p q E a a
  let r := fun e => ({e} : Finset L) ×ˢ
    (sector p q H (q e) b ×ˢ sector p q E a (p e))
  let w := fun x : Finset L × Finset L => F (powers x.1 x.2)
  let z := fun y : L × Finset L × Finset L => F (restore y.1 (powers y.2.1 y.2.2))
  let f := fun e (x : Finset L × Finset L) => (e,switchPair p q E a e x.1 x.2)
  let g := fun e (y : L × Finset L × Finset L) => recoverPair p q E a e y.2
  have h : ∑ x ∈ s, w x ≤ ∑ e ∈ T, ∑ y ∈ r e, z y := by
    apply sum_labelled T s r w z f g (fun _ => hf _)
    intro x hX
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hX
    obtain ⟨i,hi'⟩ := exit_exists ha hb hi hx hA hB
    exact ⟨i,hi'.1,Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,switch_mem he hi' hA hB⟩,
      switch_recover hi',congrArg F (switch_powers hi')⟩
  simpa only [s,r,w,z,Finset.sum_product,Finset.sum_singleton] using h

/-- Choose one exact multiplicity pattern. No cancellation between different
monomials is needed, even for parallel bonds. -/
theorem switch_coefficient (m : L → ℕ)
    (ha : S a) (hb : ¬ S b) (he : E ⊆ H)
    (hi : ∀ e ∈ E, S (p e) ∧ S (q e))
    (hx : ∀ e ∈ H, e ∉ E → (S (p e) ∨ S (q e)) → e ∈ T ∧ S (p e) ∧ ¬ S (q e)) :
    let F := fun w : L → ℕ => Set.indicator {m} (fun _ => (1 : ℝ)) w
    (∑ A ∈ sector p q H a b, ∑ B ∈ sector p q E a a, F (powers A B)) ≤
      ∑ e ∈ T, ∑ A ∈ sector p q H (q e) b, ∑ B ∈ sector p q E a (p e),
        F (restore e (powers A B)) :=
  switch_functional _ (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) ha hb he hi hx

end Susc.Free.SL
end
end IsingStability.Stopped
