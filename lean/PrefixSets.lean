import PathSets

/-!
# Simultaneous path sets at any intermediate time

Split an arbitrary word after the first k letters. The forward set at k
uses the prefix and the dependency set at k uses the untouched suffix.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Words
variable {Ω : Type} {n : ℕ} (a : Fin n → Ω) {k : ℕ} (hk : k ≤ n)

def pathPrefix (i : Fin k) : Ω := a (Fin.castLE hk i)

def pathSuffix (i : Fin (n-k)) : Ω := a ⟨k + i.val, by omega⟩

theorem pathPrefix_full : pathPrefix a le_rfl = a := rfl

theorem pathPrefix_zero : pathPrefix a (Nat.zero_le n) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

theorem pathSuffix_zero : pathSuffix a (Nat.zero_le n) = a := by
  funext i
  exact congrArg a (Fin.ext (Nat.zero_add i.val))

theorem path_append :
    Fin.append (pathPrefix a hk) (pathSuffix a hk) = a ∘ Fin.cast (Nat.add_sub_of_le hk) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    rfl
  · intro j
    rw [Fin.append_right]
    rfl

end Words

variable {C S E V : Type} (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)
  {n : ℕ} (a : Fin n → Toss V s) {k : ℕ} (hk : k ≤ n)

theorem infection_cast {m : ℕ} (he : m = n) (U : Set (C ⊕ S)) :
    infection g ψ s (a ∘ Fin.cast he) U = infection g ψ s a U := by
  subst m
  rfl

theorem backCone_cast {m : ℕ} (he : m = n) (K : Set (C ⊕ S)) :
    backCone g ψ s (a ∘ Fin.cast he) K = backCone g ψ s a K := by
  subst m
  rfl

include hk in
theorem infection_split (U : Set (C ⊕ S)) :
    infection g ψ s a U = infection g ψ s (pathSuffix a hk)
      (infection g ψ s (pathPrefix a hk) U) := by
  rw [← infection_append, path_append, infection_cast]

include hk in
theorem backCone_split (K : Set (C ⊕ S)) :
    backCone g ψ s a K = backCone g ψ s (pathPrefix a hk)
      (backCone g ψ s (pathSuffix a hk) K) := by
  rw [← backCone_append, path_append, backCone_cast]

include hk in
theorem infection_prefix_subset (U : Set (C ⊕ S)) :
    infection g ψ s (pathPrefix a hk) U ⊆ infection g ψ s a U := by
  rw [infection_split g ψ s a hk U]
  exact infection_includes _ _ _ _ _

include hk in
theorem backCone_suffix_subset (K : Set (C ⊕ S)) :
    backCone g ψ s (pathSuffix a hk) K ⊆ backCone g ψ s a K := by
  rw [backCone_split g ψ s a hk K]
  exact backCone_includes _ _ _ _ _

theorem infection_prefix_zero (U : Set (C ⊕ S)) :
    infection g ψ s (pathPrefix a (Nat.zero_le n)) U = U := infection_zero _ _ _ _ _

theorem backCone_suffix_full (K : Set (C ⊕ S)) :
    backCone g ψ s (pathSuffix a le_rfl) K = K := by
  have h := backCone_cast g ψ s (pathSuffix a le_rfl) (Nat.sub_self n).symm K
  exact h.symm.trans (backCone_zero _ _ _ _ _)

end
end IsingStability.Stopped
