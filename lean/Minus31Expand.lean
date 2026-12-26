import Minus31Resample

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (p q : L → V) (b : V) (E : Finset L)

variable (K h : ℝ)

def part (f : Spin V → ℝ) (A : Finset L) :=
  ∑ x : Spin V, if x b = false ∧ FK.Sat p q A x then
    f x * weight (FK.act K) h (x,A) else 0

def boundary (D : Finset L) (x : Spin V) : ℝ :=
  if x b = false ∧ FK.Sat p q D x then FK.act K ^ D.card else 0

theorem expand (f : Spin V → ℝ) (I D : Finset L) (hd : Disjoint D I) :
    (Real.exp (-K)) ^ I.card * ∑ B ∈ I.powerset, part p q b K h f (D ∪ B) =
      ∑ x, f x * (boundary p q b K D x * avg (energy p q K h I) x) := by
  unfold part
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [avg,energy,Real.exp_add,FK.exp_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hs : FK.Sat p q (D ∪ B) x ↔ FK.Sat p q D x ∧ FK.Sat p q B x := by simp [FK.Sat,or_imp,forall_and]
  have he : Disjoint D B := hd.mono_right (Finset.mem_powerset.mp hB)
  simp only [weight,boundary,Finset.card_union_of_disjoint he,pow_add,hs,← and_assoc]
  split_ifs <;> first | ring1 | tauto

omit [DecidableEq L] in
theorem decomp (f : Spin V → ℝ) (P : Finset L → Prop) :
    (∑ z ∈ (admissible p q b E).filter (fun z => P z.2),
        f z.1 * weight (FK.act K) h z) =
    ∑ A ∈ E.powerset.filter P, part p q b K h f A := by
  rw [admissible,Finset.filter_filter,Finset.sum_filter,Finset.sum_product,Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : P A <;> simp [hA,part]

omit [DecidableEq L] in
theorem total (f : Spin V → ℝ) :
    (∑ z ∈ admissible p q b E, f z.1 * weight (FK.act K) h z) =
    ∑ A ∈ E.powerset, part p q b K h f A := by
  simpa using
    decomp p q b E K h f (fun _ => True)

theorem expand_total (f : Spin V → ℝ) :
    (Real.exp (-K)) ^ E.card *
      (∑ z ∈ admissible p q b E, f z.1 * weight (FK.act K) h z) =
    ∑ x : Spin V, if x b = false then f x * Real.exp (energy p q K h E x) else 0 := by
  rw [total]
  simpa [boundary,FK.Sat,avg,ite_mul,mul_ite] using
    expand p q b K h f E ∅ (Finset.disjoint_empty_left _)

end
end IsingStability.Stopped.Susc.Free.SL.Minus


