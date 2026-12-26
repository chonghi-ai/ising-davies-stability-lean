import PoissonWeight
import Mathlib.Data.Fintype.Perm

/-!
# Counting interleavings of independent clocks

A site word suppresses the individual ring labels. For each target word
with the same counts, a relabelling is exactly one bijection per site.
This proves the multiplicity identity needed for exchangeable orders.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} {n : ℕ}

def clockRelabelling (u v : Fin n → A) :
    {π : Equiv.Perm (Fin n) // u ∘ π = v} ≃
      ((i : A) → {j // v j = i} ≃ {j // u j = i}) where
  toFun π i := Equiv.subtypeEquiv π.val fun j => by
    change v j = i ↔ u (π.val j) = i
    rw [← Function.comp_apply (f := u) (g := π.val), π.property]
  invFun f := ⟨Equiv.ofFiberEquiv f, funext (Equiv.ofFiberEquiv_map f)⟩
  left_inv _ := rfl
  right_inv f := by
    funext i
    refine Equiv.ext fun j => ?_
    obtain ⟨j,rfl⟩ := j
    rfl

variable [DecidableEq A]

def clockProfile (u : Fin n → A) (i : A) : ℕ :=
  Fintype.card {j // u j = i}

theorem clockProfile_perm (u : Fin n → A) (π : Equiv.Perm (Fin n)) :
    clockProfile (u ∘ π) = clockProfile u := by
  funext i
  exact Fintype.card_congr (Equiv.subtypeEquiv π (fun _ => Iff.rfl))

theorem clockProfile_reorder (u v : Fin n → A) (h : clockProfile v = clockProfile u) :
    ∃ π : Equiv.Perm (Fin n), u ∘ π = v := by
  let e (i : A) : {j // v j = i} ≃ {j // u j = i} :=
    Fintype.equivOfCardEq (congrFun h i)
  exact ⟨_, ((clockRelabelling u v).symm e).property⟩

variable [Fintype A]

theorem clockProfile_sum (u : Fin n → A) : ∑ i, clockProfile u i = n := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, clockProfile] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv u)

theorem clockProfile_factorial (u : Fin n → A) :
    Fintype.card {v : Fin n → A // clockProfile v = clockProfile u} *
      (∏ i, (clockProfile u i).factorial) = n.factorial := by
  let S := {v : Fin n → A // clockProfile v = clockProfile u}
  let f : Equiv.Perm (Fin n) → S := fun π => ⟨u ∘ π, clockProfile_perm u π⟩
  have hf (v : S) : Fintype.card {π // f π = v} = ∏ i, (clockProfile u i).factorial := by
    let e : {π // f π = v} ≃ {π : Equiv.Perm (Fin n) // u ∘ π = v.val} :=
      Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
    rw [Fintype.card_congr (e.trans (clockRelabelling u v.val)), Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    let b : {j // v.val j = i} ≃ {j // u j = i} :=
      Fintype.equivOfCardEq (congrFun v.property i)
    exact (Fintype.card_equiv b).trans (congrArg Nat.factorial (congrFun v.property i))
  have ht := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin] at ht
  simpa only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul] using ht

end
end IsingStability.Stopped

