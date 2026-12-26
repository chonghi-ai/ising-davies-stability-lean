import Minus31Flip
import Free26Coupling

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {V L : Type} [Fintype V] [DecidableEq V]

def energy (p q : L → V) (K h : ℝ) (A : Finset L) (x : Spin V) :=
  logWt p q K A x + h * ∑ i, spinSign (x i)

def fixMean (A : Spin V → ℝ) (b : V) (f : Spin V → ℝ) :=
  (∑ x : Spin V, if x b = false then f x * Real.exp (A x) else 0) /
  (∑ x : Spin V, if x b = false then Real.exp (A x) else 0)

def origin (d R : ℕ) : Vertex d R := some ⟨0,zero_in d R⟩

def obs (d R : ℕ) (x : Spin (Vertex d R)) := spinSign (x (origin d R))

theorem obs_abs (d R : ℕ) (x : Spin (Vertex d R)) : |obs d R x| = 1 := by
  unfold obs
  cases x (origin d R) <;> norm_num [spinSign]

end
end IsingStability.Stopped.Susc.Free.SL.Minus
