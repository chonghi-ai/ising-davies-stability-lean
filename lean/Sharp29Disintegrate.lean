import Sharp29Pivotal

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V] [DecidableEq V]

theorem fiber_sum (H : Finset L) (b : V) (f : Finset L → ℝ) :
    ∑ S : Finset V, ∑ A ∈ fiber p q H b S, f A = ∑ A ∈ H.powerset, f A := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem fiber_link (H : Finset L) (a b : V) (S : Finset V) (K : ℝ) :
    (∑ A ∈ fiber p q H b S, (1 - link p q a b A) * wt p q (act K) A) =
    if a ∈ S then ∑ A ∈ fiber p q H b S, wt p q (act K) A else 0 := by
  rw [show (if a ∈ S then ∑ A ∈ fiber p q H b S, wt p q (act K) A else 0) =
      ∑ A ∈ fiber p q H b S, (if a ∈ S then wt p q (act K) A else 0) by split <;> simp_all]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hz := (Finset.mem_filter.mp hA).2
  have h : a ∈ S ↔ ¬Con p q A a b := by
    rw [← hz,zone_mem]
    exact not_congr ⟨fun hc x hx => (hc x hx).symm,fun hc x hx => (hc x hx).symm⟩
  simp only [link,h]
  split_ifs <;> grind

variable [DecidableEq L]
theorem fiber_single (H : Finset L) (a b i j : V) (K : ℝ) (S : Finset V) (hb : b ∉ S) :
    (∑ A ∈ fiber p q H b S, single p q a b i j A * wt p q (act K) A) =
    (if a ∈ S ∧ out S i j then corr p q K (inner p q H S) a i else 0) *
      ∑ A ∈ fiber p q H b S, wt p q (act K) A := by
  split_ifs with h
  · rw [←conditional p q H K a b i h.1 hb h.2.1]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [single,(Finset.mem_filter.mp hA).2,ite_eq_left h]
  rw [zero_mul]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [single,(Finset.mem_filter.mp hA).2,ite_eq_right h,zero_mul]

theorem fiber_bonus (H : Finset L) (a b : V) (K : ℝ) (S : Finset V) (hb : b ∉ S) :
    (∑ e ∈ H, ∑ A ∈ fiber p q H b S,
      bonus p q a b (p e) (q e) A * wt p q (act K) A) =
    (if a ∈ S then cost p q K H a S else 0) * ∑ A ∈ fiber p q H b S, wt p q (act K) A := by
  simp only [bonus,add_mul, Finset.sum_add_distrib, fiber_single p q _ _ _ _ _ _ _ hb]
  by_cases h : a ∈ S
  · simp only [h,true_and,↓reduceIte,cost,Finset.sum_add_distrib,add_mul,Finset.sum_mul]
  simp [h]

end
end IsingStability.Stopped.Susc.Free.SL.FK
