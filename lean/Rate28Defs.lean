import Heat26Linear
import Cut27Linear

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section
abbrev Obs (d L : ℕ) := Spin (TorusSite d L) → ℝ

variable {d L : ℕ} (J β : ℝ)

def ip (f g : Obs d L) : ℝ := ∑ x, gibbsProb J 0 β x * f x * g x

def Centered (f : Obs d L) : Prop := ∑ x, gibbsProb J 0 β x * f x = 0

def P (i : TorusSite d L) (f : Obs d L) : Obs d L :=
  fun x => f x + isingRate β (torusLoss J 0 i x) * (f (fullFlip i x) - f x)

def sweep (l : List (TorusSite d L)) (f : Obs d L) : Obs d L :=
  l.foldl (fun g i => P J β i g) f

def B (l : List (TorusSite d L)) (f : Obs d L) := sweep J β l.reverse (sweep J β l f)

def rho (d L : ℕ) (J β : ℝ) : ℝ := (1 + mswSpectralGap d L (β*J) / (4*(d:ℝ)^2))⁻¹

def C (l : List (TorusSite d L)) (f : Obs d L) : Obs d L :=
  (2 / rho d L J β) • B J β l f - f

def Complete (l : List (TorusSite d L)) : Prop := l.Nodup ∧ ∀ i, i ∈ l

def obs (i : TorusSite d L) : Obs d L := fun x => spinSign (x i)

theorem sweep_nil (f : Obs d L) : sweep J β [] f = f := rfl

theorem sweep_cons (i : TorusSite d L) (l : List (TorusSite d L)) (f : Obs d L) :
    sweep J β (i::l) f = sweep J β l (P J β i f) := rfl

theorem sweep_append (l k : List (TorusSite d L)) (f : Obs d L) :
    sweep J β (l++k) f = sweep J β k (sweep J β l f) := List.foldl_append

end
end IsingStability.Stopped.Susc.Rate
