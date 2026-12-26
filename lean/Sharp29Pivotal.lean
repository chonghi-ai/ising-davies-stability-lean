import Sharp29Slice

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V] [DecidableEq V]

def single (a b i j : V) (A : Finset L) :=
  if a ∈ zone p q b A ∧ out (zone p q b A) i j then link p q a i A else 0

def bonus (a b i j : V) (A : Finset L) := single p q a b i j A + single p q a b j i A

theorem pivotal (a b i j : V) (A : Finset L) :
    single p q a b i j A * cnt p q A ≤
      spinSum p q A (fun x => sgn a b x * sgn i j x) := by
  have hu := spin_nonneg p q A ((sgn_sign a b).mul (sgn_sign i j))
  unfold single link
  split_ifs with h h'
  · have hc : Con p q A b j := not_not.mp (mt (zone_mem p q b j A).mpr h.2.2)
    rw [one_mul]
    apply Eq.ge
    apply spin_constant
    intro x hx
    rw [sgn,sgn,h' x hx,hc x hx,← sq]
    rcases (sgn_sign i j).1 x with h | h <;> unfold sgn at h <;> norm_num [h]
  all_goals simpa using hu

theorem quad (a b i j : V) (A : Finset L) :
    (link p q a b A * link p q i j A + bonus p q a b i j A) * cnt p q A ≤
      spinSum p q A (fun x => sgn a b x * sgn i j x) := by
  unfold bonus
  by_cases h : a ∈ zone p q b A
  · have hl : link p q a b A = 0 := ite_eq_right (fun hu =>
      (zone_mem p q b a A).mp h (fun x hx => (hu x hx).symm))
    rw [hl,zero_mul,zero_add]
    by_cases ht : i ∈ zone p q b A
    · have he : single p q a b j i A = 0 := ite_eq_right (fun h => h.2.2 ht)
      rw [he,add_zero]
      exact pivotal p q a b i j A
    have he : single p q a b i j A = 0 := ite_eq_right (fun h => ht h.2.1)
    rw [he,zero_add]
    have eq : sgn j i = sgn i j := by funext x; rw [sgn,sgn,mul_comm]
    simpa only [eq] using pivotal p q a b j i A
  have hc : Con p q A b a := not_not.mp (mt (zone_mem p q b a A).mpr h)
  have hl : link p q a b A = 1 := ite_eq_left (fun x hx => (hc x hx).symm)
  simp only [hl,single,h,false_and,↓reduceIte,add_zero,one_mul,←spin_pair]
  apply Eq.le
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · simp only [sgn_one (hc x hx).symm,one_mul]
  rfl

end
end IsingStability.Stopped.Susc.Free.SL.FK
