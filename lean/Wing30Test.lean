import Wing30Ratio
import Geo30Defs
import Ent30Quasi

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
def grad (p : Spin V → ℝ) (F : Spin V → ℝ) (i : V) :=
  ∑ x, p x * (F (fullFlip i x) - F x)^2

theorem avg_grad (p : Spin V → ℝ) (hp : ∀ x, 0 ≤ p x) (F : Spin V → ℝ) (I A : Finset V) :
    ∑ a, Ent.mass p (view A) a * (∑ i ∈ I, grad (Ent.cond p (view A) a) F i) =
      ∑ i ∈ I, grad p F i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Ent.disintegrate p (view A) (fun x => (F (fullFlip i x) - F x)^2) hp

variable {d L : ℕ} (J h β : ℝ)

def Test (I : Finset (TorusSite d L)) (H : ℝ) (W : TorusSite d L → ℝ) :=
  ∃ (τ : Spin (TorusSite d L)) (F : Spin (TorusSite d L) → ℝ),
    H = Ent.H (pin J h β I τ) (fun x => F x ^ 2) ∧ W = grad (pin J h β I τ) F

theorem test_nn (I : Finset (TorusSite d L)) (H : ℝ) (W : TorusSite d L → ℝ)
    (ht : Test J h β I H W) (i : TorusSite d L) : 0 ≤ W i := by
  obtain ⟨τ,F,_,rfl⟩ := ht
  exact Finset.sum_nonneg fun x _ => mul_nonneg (pin_nn J h β I τ x) (sq_nonneg _)

theorem child {I A : Finset (TorusSite d L)} (ha : A ⊆ I)
    (τ : Spin (TorusSite d L)) (F : Spin (TorusSite d L) → ℝ)
    {c : ℝ} (hP : Geo.P (Test J h β) (I \ A) c) :
    let p := pin J h β I τ
    ∑ a, Ent.mass p (view A) a * Ent.H (Ent.cond p (view A) a) (fun x => F x ^ 2) ≤
      c * ∑ i ∈ I \ A, grad p F i := by
  let p := pin J h β I τ
  have hp : ∀ x, 0 ≤ p x := pin_nn _ _ _ _ _
  dsimp only
  rw [← avg_grad p hp F (I \ A) A,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm c,pin_cond J h β I A τ ha]
  exact mul_le_mul_of_nonneg_left (hP _ _ ⟨_,F,rfl,rfl⟩) (Ent.mass_nn _ _ hp _)

end
end IsingStability.Stopped.Wing
