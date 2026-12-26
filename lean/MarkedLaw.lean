import LocalResponse
import PoissonMoment
import PoissonHeat

/-!
# A finite-dimensional input for a marked-clock process

For a fixed observation time use the superposed clocks of a finite
window. Conditional on n rings, the sites are uniform and the marks
are coded by the finite partition into heat-bath thresholds. A
conditional response only has to respect local histories. There is
no error estimate or torus limit in this input.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

def MarkedWindow (s : Finset ℝ) (p : A → Spin A → ℝ) (depth : A → ℕ)
    (k : ℕ) (x : A) (t y : ℝ) : Prop :=
  let r := (Fintype.card A:ℝ)
  ∃ z : ∀ n : ℕ, (Fin n → Toss A s) → ℝ, LocalResponse s p depth k x z ∧
    HasSum (fun n => poissonWeight (r*t) n * wordResponse s z (1/r) n) y

/-- The code for the cube [-R-1,R+1]^d is a torus of side 2R+3.
The update constraint stops at graph depth R. Thus the wrap edges
in the outer layer are never imposed on the process being identified. -/
def MarkedClockInput (d : ℕ) (J h β : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (R : ℕ), 1 ≤ R →
    let b := 2*R+3
    let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
    let p := torusProb (d := d) (b := b) J h β
    MarkedWindow (heatThresholds p) p (torusDepth x) (R+1) x t (g t)

theorem marked_window_compare (s : Finset ℝ) (p : A → Spin A → ℝ)
    (depth : A → ℕ) (k : ℕ) (x : A) (t y : ℝ)
    (hg : MarkedWindow s p depth k x t y) (ht : 0 ≤ t) (hk : 1 ≤ k)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : A → Finset A) (D : ℕ) (hD : 0 < D) (hdegree : ∀ z, (N z).card ≤ D)
    (hstep : ∀ u v, v ∈ N u → depth v ≤ depth u + 1)
    (hl : ∀ i, ∀ σ τ, (∀ j ∈ N i, σ j = τ j) → p i σ = p i τ)
    (hx : depth x = 0) (hp : ∀ i σ, p i σ ∈ s) (hmn : ∀ i, Monotone (p i)) :
    |y - heatGap p t x| ≤ ((D:ℝ)*t)^k / (k.factorial:ℝ) / (D:ℝ) := by
  obtain ⟨z,hz,hm⟩ := hg
  let r := (Fintype.card A:ℝ)
  have : Nonempty A := ⟨x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div, div_self hr.ne']
  have hy := poisson_heat_gap p s hs h1 hp hmn r hr t x
  have hw := tossMass_nonneg A s hs (by positivity : 0 ≤ 1/r) hsize
  refine poisson_gap_bound D k hk hD r t hr ht (wordResponse s z (1/r))
    (fun n => wordEvent (tossMass A s (1/r)) n
      (fun a => heatRun p s a (fun _ => true) x ≠ heatRun p s a (fun _ => false) x))
    y _ hm hy ?_
  exact fun n => (response_error s p depth k x z hz _ hw n).trans
    (exterior_binomial s p depth k hs h1 (1/r) (by positivity) hsize N D hdegree hstep hl n x hx)

end
end IsingStability.Stopped

