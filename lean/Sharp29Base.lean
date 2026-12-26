import Sharp29Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

def Sat (A : Finset L) (x : Spin V) := ∀ e ∈ A, x (p e) = x (q e)

def Con (A : Finset L) (a b : V) := ∀ x, Sat p q A x → x a = x b

def link (a b : V) (A : Finset L) : ℝ := if Con p q A a b then 1 else 0

def sgn (a b : V) (x : Spin V) := spinSign (x a) * spinSign (x b)

theorem sgn_sign (a b : V) : Sign (sgn a b) := (sign_at a).mul (sign_at b)

theorem sgn_one {a b : V} {x : Spin V} (h : x a = x b) : sgn a b x = 1 := by
  rw [sgn,h,edge_square]

theorem sgn_neg {a b : V} {x : Spin V} (h : x a ≠ x b) : sgn a b x = -1 := by
  cases h₁ : x a <;> cases h₂ : x b <;> norm_num [sgn,spinSign,h₁,h₂] at ⊢ <;> grind

theorem link_nn (a b : V) (A : Finset L) : 0 ≤ link p q a b A := by
  unfold link
  split <;> norm_num

theorem link_mono (a b : V) : Monotone (link p q a b) := by
  intro A B h
  have hu : Con p q A a b → Con p q B a b :=
    fun hx x hs => hx x (fun e he => hs e (h he))
  unfold link
  split_ifs <;> first | norm_num; tauto | norm_num

variable [Fintype V] [DecidableEq V]

def spinSum (A : Finset L) (f : Spin V → ℝ) := ∑ x, if Sat p q A x then f x else 0

def cnt (A : Finset L) := spinSum p q A (fun _ => 1)

theorem cnt_pos (A : Finset L) : 0 < cnt p q A := by
  unfold cnt spinSum
  have ht : Sat p q A (fun _ => true) := fun _ _ => rfl
  exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    ⟨_,Finset.mem_univ _,by rw [ite_eq_left ht]; norm_num⟩

theorem spin_constant (A : Finset L) {f : Spin V → ℝ} (hf : ∀ x, Sat p q A x → f x = 1) :
    spinSum p q A f = cnt p q A := by
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> tauto

theorem spin_zero (A : Finset L) {f : Spin V → ℝ} (hf : Sign f) {z : Spin V}
    (hs : Sat p q A z) (hz : f z = -1) : spinSum p q A f = 0 := by
  have he (x : Spin V) : Sat p q A (turn z x) ↔ Sat p q A x := by
    unfold Sat
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    simp only [turn,Equiv.coe_fn_mk,hs i hi]
    split <;> simp
  have hh := Equiv.sum_comp (turn z) (fun x => if Sat p q A x then f x else (0:ℝ))
  simp only [he,hf.2,hz,neg_one_mul,show ∀ x, (if Sat p q A x then -f x else 0) = -(if Sat p q A x then f x else 0) by intro x; split <;> simp,Finset.sum_neg_distrib] at hh
  unfold spinSum
  linarith

theorem spin_nonneg (A : Finset L) {f : Spin V → ℝ} (hf : Sign f) :
    0 ≤ spinSum p q A f := by
  by_cases h : ∀ x, Sat p q A x → f x = 1
  · rw [spin_constant p q A h]
    exact (cnt_pos p q A).le
  push Not at h
  obtain ⟨z,hs,hz⟩ := h
  exact (spin_zero p q A hf hs ((hf.1 z).resolve_left hz)).ge

theorem spin_pair (A : Finset L) (a b : V) :
    spinSum p q A (sgn a b) = link p q a b A * cnt p q A := by
  unfold link
  split_ifs with h
  · rw [one_mul]
    exact spin_constant p q A fun x hx => sgn_one (h x hx)
  unfold Con at h
  push Not at h
  obtain ⟨z,hs,hz⟩ := h
  rw [zero_mul]
  exact spin_zero p q A (sgn_sign _ _) hs (sgn_neg hz)

end
end IsingStability.Stopped.Susc.Free.SL.FK
