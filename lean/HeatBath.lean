import StoppedDerivative
import TorusShell

/-!
# Classical heat-bath generator on observables

Each site is refreshed at rate one. Its mark threshold is the probability
of writing +1, and a write leaves all other sites unchanged. For the torus
we use the same local field and sign convention as in the Davies terms.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def heatQ (p : V → Spin V → ℝ) : (Spin V → ℝ) →L[ℝ] (Spin V → ℝ) where
  toFun f x := ∑ i, (weigh (p i x) (fun b => f (Function.update x i b)) - f x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, weigh, smul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by abel)
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, weigh, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  cont := by
    apply continuous_pi
    intro x
    apply continuous_finsetSum
    intro i _
    unfold weigh
    fun_prop

theorem heatQ_apply (p : V → Spin V → ℝ) (f : Spin V → ℝ) (x : Spin V) :
    heatQ p f x = ∑ i, (weigh (p i x) (fun b => f (Function.update x i b)) - f x) := rfl

def spinObs (x : V) (σ : Spin V) : ℝ := spinSign (σ x)

/-- The semigroup definition of the half-difference of the two spin means. -/
def heatGap (p : V → Spin V → ℝ) (T : ℝ) (x : V) : ℝ :=
  (evolveAt (heatQ p) T (spinObs x) (fun _ => true) -
   evolveAt (heatQ p) T (spinObs x) (fun _ => false)) / 2

variable {d b : ℕ}

def torusProb (J h β : ℝ) (x : TorusSite d b) (σ : Spin (TorusSite d b)) : ℝ :=
  isingProb β (graphField torusNbr J h x σ)

theorem torusProb_mem (J h β : ℝ) (x : TorusSite d b) (σ : Spin (TorusSite d b)) :
    torusProb J h β x σ ∈ Set.Icc (0 : ℝ) 1 := isingProb_mem _ _

theorem torusProb_mono (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (x : TorusSite d b) :
    Monotone (torusProb J h β x) := by
  intro σ τ hστ
  apply isingProb_mono hβ
  unfold graphField
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => spinSign_mono (hστ i))) hJ) _

end
end IsingStability.Stopped
