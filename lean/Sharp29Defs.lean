import Cut27Test

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V]
variable (p q : L → V)

def inner (H : Finset L) (S : Finset V) := H.filter fun e => p e ∈ S ∧ q e ∈ S

def out (S : Finset V) (u v : V) : Prop := u ∈ S ∧ v ∉ S

def cost (K : ℝ) (H : Finset L) (a : V) (S : Finset V) : ℝ :=
  ∑ e ∈ H, ((if out S (p e) (q e) then corr p q K (inner p q H S) a (p e) else 0) +
    (if out S (q e) (p e) then corr p q K (inner p q H S) a (q e) else 0))

def sep (K : ℝ) (H : Finset L) (a b : V) : Prop :=
  ∀ S : Finset V, a ∈ S → b ∉ S → 1 ≤ cost p q K H a S

theorem no_low {K : ℝ} {H : Finset L} {a b : V} (hs : ¬sep p q K H a b) :
    ∃ S : Finset V, a ∈ S ∧ b ∉ S ∧ cost p q K H a S < 1 := by
  unfold sep at hs
  push Not at hs
  exact hs

end
end IsingStability.Stopped.Susc.Free.SL.FK
