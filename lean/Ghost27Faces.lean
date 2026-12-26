import Ghost27Entries

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

/-- Multiplicity at the ghost counts edge labels, including parallel edges. -/
def multiplicity (i : ↥(cube d N)) : ℕ :=
  ((H d N).filter fun e => p0 e = some i ∧ q0 e = none).card

theorem ghost_directions (i : ↥(cube d N)) :
    multiplicity i =
      (Finset.univ.filter (fun k => phaseMove i.val k ∉ cube d N)).card := by
  have he : ((H d N).filter fun e => p0 e = some i ∧ q0 e = none) =
      ({i} : Finset ↥(cube d N)) ×ˢ
        (Finset.univ.filter (fun k => phaseMove i.val k ∉ cube d N)) := by
    ext ⟨j,k⟩
    simp only [Finset.mem_filter,H_mem,Finset.mem_product,Finset.mem_singleton,Finset.mem_univ,
      true_and,p0,Option.some.injEq,q0]
    by_cases h : j = i
    · subst j
      split <;> simp_all
    simp [h]
  rw [multiplicity,he,Finset.card_product,Finset.card_singleton,one_mul]

theorem ghost_faces (i : ↥(cube d N)) :
    multiplicity i = ∑ j : Fin d,
        ((if embed d N i j = Fin.last (2*N) then 1 else 0) +
         (if embed d N i j = 0 then 1 else 0)) := by
  rw [ghost_directions,Finset.card_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  simp only [step_tests,Fin.ext_iff,Fin.val_last,Fin.val_zero,Bool.false_eq_true,
    ↓reduceIte,not_not]
  split_ifs <;> omega

theorem singleton_multiplicity (i : ↥(cube d 0)) : multiplicity i = 2*d := by
  rw [ghost_faces]
  have he (j : Fin d) : embed d 0 i j = 0 := by apply Fin.ext; change _ = 0; omega
  simp [he,show Fin.last (2*0) = 0 from rfl,mul_comm]

theorem facet_size (j : Fin d) (a : Fin (2*N+1)) :
    (∑ i : ↥(cube d N), if embed d N i j = a then (1:ℕ) else 0) = (2*N+1)^(d-1) := by
  let e := (embed d N).trans (Equiv.piSplitAt j (fun _ => Fin (2*N+1)))
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  have he (k : Fin (2*N+1)) (u : {t // t ≠ j} → Fin (2*N+1)) :
      embed d N (e.symm (k,u)) j = k := congrArg Prod.fst (e.apply_symm_apply (k,u))
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),mul_one,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_subtype_compl (· = j)]
  simp

theorem ghost_degree (d N : ℕ) :
    ((H d N).filter fun e => q0 e = none).card = 2*d*(2*N+1)^(d-1) := by
  have he : (∑ i : ↥(cube d N), multiplicity i) =
      ((H d N).filter fun e => q0 e = none).card := by
    simp only [multiplicity,Finset.card_filter,p0,Option.some.injEq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : q0 e = none <;> simp [h]
  rw [← he]
  simp only [ghost_faces]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,facet_size,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

end Susc.Free.SL
end
end IsingStability.Stopped
