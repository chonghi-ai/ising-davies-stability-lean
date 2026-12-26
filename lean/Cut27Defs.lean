import Free26Shell
import SlabGeoBoxLaw

/-! # Labelled Ising bonds and spin-character sources -/
set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {V L : Type} (p q : L → V)

def char (A : Finset L) (x : Spin V) : ℝ :=
  ∏ e ∈ A, (spinSign (x (p e)) * spinSign (x (q e)))

def Sources (A : Finset L) (a b : V) : Prop :=
  ∀ x : Spin V, char p q A x = spinSign (x a) * spinSign (x b)

open Classical in
def sector (H : Finset L) (a b : V) : Finset (Finset L) :=
  H.powerset.filter (fun A => Sources p q A a b)

def Z (t : ℝ) (H : Finset L) (a b : V) : ℝ :=
  ∑ A ∈ sector p q H a b, t ^ A.card

def logWt (K : ℝ) (H : Finset L) (x : Spin V) : ℝ :=
  ∑ e ∈ H, K * (spinSign (x (p e)) * spinSign (x (q e)))

def corr [Fintype V] [DecidableEq V] (K : ℝ) (H : Finset L) (a b : V) : ℝ :=
  (∑ x, (spinSign (x a) * spinSign (x b)) * Real.exp (logWt p q K H x)) /
    (∑ x, Real.exp (logWt p q K H x))

theorem char_empty (x : Spin V) : char p q ∅ x = 1 := by simp [char]

end
end IsingStability.Stopped.Susc.Free.SL
