import ClockLawStates

/-!
# Generator of the attainable-set process

The projected process has the same one-step operator for every ambient
clock alphabet containing an embedded copy of the window.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V]
    (e : A ↪ V) (s : Finset ℝ) (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ)

def clockStateQ : (ClockStates A → ℝ) →L[ℝ] (ClockStates A → ℝ) where
  toFun F S := ∑ i : A, ((∑ m ∈ s, Midpoint.mass s m *
    F (clockNext p depth k (some i) (Midpoint.mark s m) S)) - F S)
  map_add' F G := by
    funext S
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro i
    abel
  map_smul' r F := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul,mul_sub,Finset.mul_sum]
    apply Fintype.sum_congr
    intro i
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    ring
  cont := by
    apply continuous_pi
    intro S
    apply continuous_finsetSum
    intro i _
    fun_prop

variable (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
include hs h1

theorem clockState_one (δ : ℝ) (F : ClockStates A → ℝ) :
    (∑ t : Toss V s, tossMass V s δ t • (fun S =>
      F (clockNext p depth k (clockSite e t.1) (Midpoint.mark s t.2.val) S))) =
      (1 + δ • clockStateQ s p depth k) F := by
  funext S
  simp only [Finset.sum_apply,Pi.smul_apply]
  let g := fun i v => F (clockNext p depth k i v S)
  rw [clock_mean e s hs h1 δ g (fun _ => rfl)]
  have h := toss_average A s hs h1 δ (F S) (fun i v => g (some i) v)
  refine Eq.trans ?_ (h.trans ?_)
  · apply Fintype.sum_congr
    rintro ⟨_|i,m⟩ <;> rfl
  · rfl

theorem clockState_power (δ : ℝ) (n : ℕ) (F : ClockStates A → ℝ) :
    (∑ a : Fin n → Toss V s, wordMass (tossMass V s δ) a •
      F (clockStates s p depth k (readClock e s ∘ a))) =
      ((1 + δ • clockStateQ s p depth k)^n) F (clockStart depth k) := by
  induction n generalizing F with
  | zero =>
    rw [Fintype.sum_unique, pow_zero]
    simp only [wordMass, Fin.prod_univ_zero, one_smul]
    rfl
  | succ n ih =>
    have he (t : Toss V s) (a : Fin n → Toss V s) :
        readClock e s ∘ Fin.snoc a t = Fin.snoc (readClock e s ∘ a) (readClock e s t) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
    rw [word_sum_snoc _ n (fun a => F (clockStates s p depth k (readClock e s ∘ a))),
      pow_succ]
    simp only [he,clockStates_snoc,readClock]
    let M := (1 + δ • clockStateQ s p depth k)^n
    change _ = M ((1 + δ • clockStateQ s p depth k) F) (clockStart depth k)
    rw [← clockState_one e s p depth k hs h1, map_sum, Finset.sum_apply]
    apply Fintype.sum_congr
    intro t
    rw [map_smul,Pi.smul_apply]
    exact congrArg (fun r : ℝ => tossMass V s δ t • r)
      (ih (fun S => F (clockNext p depth k (clockSite e t.1)
        (Midpoint.mark s t.2.val) S)))

end
end IsingStability.Stopped

