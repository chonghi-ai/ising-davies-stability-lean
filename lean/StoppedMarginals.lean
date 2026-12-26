import StoppedDuhamel
import TorusInstance

/-!
# Two marginals on the stopped pair space

Both the good and the exit arrays are extended by zero to the full pair
space before taking the marginal. The exit map is applied once, between
the surviving evolution and the remaining single-copy evolution.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

inductive Side where
  | first
  | second

def Side.pick {X : Type} (a : Side) : X × X → X :=
  match a with
  | .first => Prod.fst
  | .second => Prod.snd

section Marginals
variable {C S W : Type} [Fintype C] [Fintype S] [DecidableEq S]

def survivorMarginal (a : Side) :
    (Good C S → Block W) →ₗ[ℝ] (C × S → Block W) :=
  (push a.pick).comp (push incl)

def outgoingMarginal (a : Side) :
    (Bad C S → Block W) →ₗ[ℝ] (C × S → Block W) :=
  (push a.pick).comp (push Subtype.val)

omit [DecidableEq S] in
theorem survivor_first (y : Good C S → Block W) :
    survivorMarginal .first y = goodLeft C S (Block W) y := left_embed y

omit [DecidableEq S] in
theorem survivor_second (y : Good C S → Block W) :
    survivorMarginal .second y = goodRight C S (Block W) y := right_embed y

variable {I : Type} [Fintype I] (p : I → C × S → ℝ)
    (put : I → C × S → Bool → C × S) (D : (S → Block W) →ₗ[ℝ] (S → Block W))

theorem two_generator_identity (a : Side) (y : Good C S → Block W) :
    singleGen p put D (survivorMarginal a y) =
      survivorMarginal a (killedGen p put D y) + outgoingMarginal a (exitMap p put D y) := by
  have h := stopped_generator_identities p put D y
  cases a
  · rw [survivor_first, survivor_first]
    exact h.1
  · rw [survivor_second, survivor_second]
    exact h.2

end Marginals

section Model
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

abbrev Survivors (C S E : Type) := Good (Spin C) (Spin S) → Block (Spin E)
abbrev Exits (C S E : Type) := Bad (Spin C) (Spin S) → Block (Spin E)
abbrev OneCopy (C S E : Type) := Label C S → Block (Spin E)

/-- G and J in the paper. K in these parameters denotes the exterior perturbation. -/
def survivorGen : Survivors C S E →ₗ[ℝ] Survivors C S E :=
  killedGen (pBall g J h β) (fun i => writeSpin i.val) (commonD g J h β κ K)

def departure : Survivors C S E →ₗ[ℝ] Exits C S E :=
  exitMap (pBall g J h β) (fun i => writeSpin i.val) (commonD g J h β κ K)

theorem model_generator_identity (a : Side) (y : Survivors C S E) :
    singleL g J h β κ K (survivorMarginal a y) =
      survivorMarginal a (survivorGen g J h β κ K y) +
      outgoingMarginal a (departure g J h β κ K y) := by
  rw [single_of_columns _ _ _ _ (physical_split g J h β κ K)]
  exact two_generator_identity _ _ _ a y

/-- Propagated flux at a given time of exit. -/
def propagatedExit (a : Side) (T : ℝ) (y : Survivors C S E) (s : ℝ) : OneCopy C S E :=
  blockFlow (singleL g J h β κ K) (T-s)
    (outgoingMarginal a (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y)))

theorem marginal_hasIntegral (a : Side) {T : ℝ} (hT : 0 ≤ T) (y : Survivors C S E) :
    HasBlockIntegral T (propagatedExit g J h β κ K a T y)
      (blockFlow (singleL g J h β κ K) T (survivorMarginal a y) -
       survivorMarginal a (blockFlow (survivorGen g J h β κ K) T y)) :=
  block_stopped_hasIntegral _ _ _ ((outgoingMarginal a).comp (departure g J h β κ K))
    (model_generator_identity g J h β κ K a) hT y

/-- Equation (4.4) in classical-quantum block coordinates. -/
theorem marginal_decomposition (a : Side) {T : ℝ} (hT : 0 ≤ T) (y : Survivors C S E) :
    blockFlow (singleL g J h β κ K) T (survivorMarginal a y) =
      survivorMarginal a (blockFlow (survivorGen g J h β κ K) T y) +
        blockIntegral T (propagatedExit g J h β κ K a T y) := by
  rw [(marginal_hasIntegral g J h β κ K a hT y).integral_eq hT]
  abel

end Model
end
end IsingStability.Stopped
