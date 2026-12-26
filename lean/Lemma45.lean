import StoppedMarginals

/-!
# Lemma 4.5, Stopped decomposition (lem:stop)

Here the single-copy evolution runs on the *full* matrix algebra. Both
marginals include the appropriate zero extension. The outgoing integrand
is first shown to have a tagged integral. Only then do we use its value.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Pack
variable {I W A : Type} [Fintype I] [Fintype W] [DecidableEq I]

def packCLM : BVec I W →L[ℝ] EntryFlow.Coords (I × W) where
  toFun x := EntryFlow.encode (packBlocks (decodeB x))
  map_add' x y := by
    change EntryFlow.encode (packBlocks (decodeB x + decodeB y)) = _
    rw [map_add]
    rfl
  map_smul' r x := by
    change EntryFlow.encode (packBlocks (r • decodeB x)) = _
    rw [map_smul]
    rfl
  cont := by
    apply continuous_pi
    rintro ⟨⟨i,a⟩,j,b⟩
    by_cases h : i = j
    · simp only [EntryFlow.encode, packBlocks_apply, h, ite_true]
      exact continuous_apply (j,a,b)
    · simp only [EntryFlow.encode, packBlocks_apply, ite_eq_right h]
      exact continuous_const

theorem HasBlockIntegral.pack {T : ℝ} {f : ℝ → I → Block W} {z : I → Block W}
    (hf : HasBlockIntegral T f z) :
    HasTaggedIntegral T (fun s => EntryFlow.encode (packBlocks (f s)))
      (EntryFlow.encode (packBlocks z)) :=
  HasTaggedIntegral.map hf (packCLM (I := I) (W := W))

variable [Fintype A]

def matrixIntegral (T : ℝ) (f : ℝ → Block A) : Block A :=
  EntryFlow.decode (taggedIntegral T (fun s => EntryFlow.encode (f s)))

theorem matrixIntegral_eq {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Block A} {z : Block A}
    (hf : HasTaggedIntegral T (fun s => EntryFlow.encode (f s)) (EntryFlow.encode z)) :
    matrixIntegral T f = z :=
  congrArg EntryFlow.decode (hf.integral_eq hT)

theorem matrixIntegral_zero_time (f : ℝ → Block A) : matrixIntegral 0 f = 0 := by
  rw [matrixIntegral, taggedIntegral_zero_time]
  rfl

end Pack

section Model
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

/-- Use the actual matrix generator from Batch 03 at every nonnegative time. -/
theorem single_flow_packed (t : ℝ) (ht : 0 ≤ t) (z : OneCopy C S E) :
    packBlocks (blockFlow (singleL g J h β κ K) t z) =
      EntryFlow.flow (cutGen g J h β κ K) t (packBlocks z) :=
  blockFlow_restricted _ (cut_invariant g J h β κ K) t ht z

/-- J is the departure map. At time s the input is still evolved by G.
The exit block then evolves for T-s under the single-copy generator. -/
def matrixExit (a : Side) (T : ℝ) (y : Survivors C S E) (s : ℝ) :
    Block (Basis3 C S E) :=
  EntryFlow.flow (cutGen g J h β κ K) (T-s)
    (packBlocks (outgoingMarginal a (departure g J h β κ K
      (blockFlow (survivorGen g J h β κ K) s y))))

theorem matrixExit_eq (a : Side) (T : ℝ) (y : Survivors C S E) (s : ℝ) (hs : s ≤ T) :
    packBlocks (propagatedExit g J h β κ K a T y s) =
      matrixExit g J h β κ K a T y s :=
  single_flow_packed g J h β κ K (T-s) (sub_nonneg.mpr hs) _

/-- Convergence to the endpoint difference in the norm of the full
finite matrix array, without any positivity or normalization assumptions. -/
theorem matrixExit_hasIntegral (a : Side) {T : ℝ} (hT : 0 ≤ T) (y : Survivors C S E) :
    HasTaggedIntegral T (fun s => EntryFlow.encode (matrixExit g J h β κ K a T y s))
      (EntryFlow.encode
        (EntryFlow.flow (cutGen g J h β κ K) T (packBlocks (survivorMarginal a y)) -
         packBlocks (survivorMarginal a (blockFlow (survivorGen g J h β κ K) T y)))) := by
  have hint := (marginal_hasIntegral g J h β κ K a hT y).pack
  rw [map_sub, single_flow_packed g J h β κ K T hT] at hint
  apply hint.congr
  intro s hs
  exact congrArg EntryFlow.encode (matrixExit_eq g J h β κ K a T y s hs.2)

/-- Lemma 4.5, equation (4.4), for either marginal and any block array. -/
theorem stopped_decomposition (a : Side) {T : ℝ} (hT : 0 ≤ T) (y : Survivors C S E) :
    let L := cutGen g J h β κ K
    let G := survivorGen g J h β κ K
    let out := departure g J h β κ K
    EntryFlow.flow L T (packBlocks (survivorMarginal a y)) =
      packBlocks (survivorMarginal a (blockFlow G T y)) +
      matrixIntegral T (fun s => EntryFlow.flow L (T-s)
        (packBlocks (outgoingMarginal a (out (blockFlow G s y))))) := by
  have hi := matrixIntegral_eq hT (f := matrixExit g J h β κ K a T y)
    (matrixExit_hasIntegral g J h β κ K a hT y)
  exact (add_sub_cancel _ _).symm.trans (congrArg (_ + ·) hi.symm)

end Model

/-- The cut is computed from the original, possibly overlapping support
list on a periodic lattice. This identity uses only the generator splitting. -/
theorem torus_stopped_decomposition {d L : ℕ} (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (J h β κ ε : ℝ) {I : Type} [Fintype I] (P : I → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (a : Side) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
      (ExteriorAt (torusDepth j) R)) :
    let g := torusShell d L hL j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let A := cutGen g J h β κ B
    let G := survivorGen g J h β κ B
    let out := departure g J h β κ B
    EntryFlow.flow A T (packBlocks (survivorMarginal a y)) =
      packBlocks (survivorMarginal a (blockFlow G T y)) +
      matrixIntegral T (fun s => EntryFlow.flow A (T-s)
        (packBlocks (outgoingMarginal a (out (blockFlow G s y))))) :=
  stopped_decomposition _ _ _ _ _ _ a hT y

end
end IsingStability.Stopped
