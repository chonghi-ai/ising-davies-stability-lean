import Sweep28

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ) (l : List (TorusSite d L)) (f : Obs d L)

def pair : ℕ → Obs d L × Obs d L
  | 0 => (f,0)
  | k+1 =>
    let p := pair k
    let w := p.1 + C J β l p.2
    (C J β l w - p.2, w)

def U (k : ℕ) := (pair J β l f k).1
def V (k : ℕ) := (pair J β l f k).2

theorem C_zero : C J β l 0 = 0 := by
  simpa using C_smul J β l 0 (0 : Obs d L)

theorem V_next (k : ℕ) : V J β l f (k+1) = U J β l f k + C J β l (V J β l f k) := rfl

theorem U_next (k : ℕ) : U J β l f (k+1) = C J β l (V J β l f (k+1)) - V J β l f k := rfl

theorem U_start : U J β l f 1 = C J β l f := by
  rw [U_next, V_next, show V J β l f 0 = 0 from rfl, C_zero, add_zero, sub_zero]
  rfl

theorem U_rec (k : ℕ) :
    U J β l f (k+2) = (2:ℝ) • C J β l (U J β l f (k+1)) - U J β l f k := by
  have hv : C J β l (V J β l f (k+1)) = U J β l f (k+1) + V J β l f k := by
    rw [U_next,sub_add_cancel]
  rw [U_next, V_next _ _ _ _ (k+1), C_add, hv, C_add, V_next]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

include hl

theorem energy_step (v w : Obs d L) :
    ip J β (C J β l w - v) (C J β l w - v) + ip J β w w - ip J β (C J β l w) (C J β l w) =
    ip J β (w - C J β l v) (w - C J β l v) + ip J β v v - ip J β (C J β l v) (C J β l v) := by
  simp only [ip_left_sub,ip_right_sub,C_symm hl J β l w v,C_symm hl J β l v w]
  ring

theorem pair_energy (k : ℕ) :
    ip J β (U J β l f k) (U J β l f k) + ip J β (V J β l f k) (V J β l f k) -
      ip J β (C J β l (V J β l f k)) (C J β l (V J β l f k)) = ip J β f f := by
  induction k with
  | zero =>
    rw [show V J β l f 0 = 0 from rfl, C_zero,add_sub_cancel_right]
    rfl
  | succ k ih =>
    rw [U_next, energy_step hl, V_next, add_sub_cancel_right]
    exact ih

theorem pair_centered {J β : ℝ} {f : Obs d L} (hf : Centered J β f) (k : ℕ) :
    Centered J β (U J β l f k) ∧ Centered J β (V J β l f k) := by
  induction k with
  | zero => exact ⟨hf,centered_zero d L J β⟩
  | succ k ih =>
    have hv : Centered J β (V J β l f (k+1)) := centered_add ih.1 (C_centered hl l ih.2)
    exact ⟨centered_sub (C_centered hl l hv) ih.2,hv⟩

theorem pair_bound (hd : 1 ≤ d) {J β : ℝ} {l : List (TorusSite d L)} (hc : Complete l)
    {f : Obs d L} (hf : Centered J β f) (k : ℕ) :
    ip J β (U J β l f k) (U J β l f k) ≤ ip J β f f := by
  have hv := C_contraction hd hl hc (pair_centered hl l hf k).2
  linarith only [hv,pair_energy hl J β l f k]

end
end IsingStability.Stopped.Susc.Rate
