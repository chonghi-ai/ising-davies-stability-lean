import TorusInstance
import Ancilla
open IsingStability.Stopped
set_option autoImplicit false
set_option pp.proofs false

#check physical_dual
#check graphEnergy_flip
#check interior_updates_graph
#check interior_updates_and_common_evolution
#check sharedFlow_add
#check sharedFlow_deriv
#check IsGKLS.channel_cptp
#check torusDepth_shortest
#check torusNbr_card
#check cutPerturbation_gkls
#check torus_common_flow
#check torus_marginals
#check physical_split
#print IsGKLS
#print Survives

example (β m : ℝ) : isingRate β (isingLoss false m) = (1 + Real.tanh (β * m)) / 2 :=
  isingProb_tanh β m

example (β : ℝ) : isingRate β (isingLoss true 0) = 1 / 2 := by
  simp [isingRate, isingLoss, one_div]
  norm_num

example : graphEnergy (fun i : Bool => {!i}) 2 3 (fun _ => true) -
    graphEnergy (fun i : Bool => {!i}) 2 3 (Function.update (fun _ => true) true false) = -10 := by
  refine (graphEnergy_flip (fun i : Bool => {!i}) 2 3 (by intro i j; cases i <;> cases j <;> simp) true (by simp) (fun _ => true)).trans ?_
  norm_num [isingLoss, graphField, spinSign]

example (J h : ℝ) (x : Spin Bool) :
    graphEnergy (fun i : Bool => {!i}) J h x =
      -J * spinSign (x true) * spinSign (x false) - h * (spinSign (x true) + spinSign (x false)) := by
  simp [graphEnergy, isingEnergy, isingBond, neighborWeight]
  ring

-- The wrap edge in C₁₁ is at graph distance one.
example : torusDepth (d := 1) (L := 11) (fun _ => 0) (fun _ => 10) = 1 := by
  simp [torusDepth, coordDist, coordGap]

-- Touching the closed ball even at one boundary point excludes a term.
example : ¬ Survives (fun n : ℕ => n) 4 (fun (_ : Unit) n => n = 4 ∨ n = 7) () := by
  intro h
  have h4 := h 4 (Or.inl rfl)
  exact (lt_irrefl 4) h4

-- Any support entirely outside survives, including disconnected supports.
example : Survives (fun n : ℕ => n) 4 (fun (_ : Unit) n => n = 5 ∨ n = 9) () := by
  rintro n (rfl | rfl) <;> decide

-- Two dissipators may act on exactly the same matrix algebra.
example {A : Type} [Fintype A] (V Z : Block A) :
    IsGKLS (retained (1/7) (fun b : Bool => dissipator (if b then V else Z))) :=
  retained_gkls (by norm_num) (fun _ => .jump _)

-- The endpoint of zero dephasing is allowed, even on the smallest simple torus.
example (j : TorusSite 1 3) (J h β : ℝ)
    (y : Spin (LayersAt (torusDepth j) 4) → Block (Spin (ExteriorAt (torusDepth j) 4))) :
    sharedFlow (torusShell 1 3 (by decide) j 4) J h β 0 0 0 y = y :=
  sharedFlow_zero _ _ _ _ _ _ _

-- Type-check the whole 4.3 conjunction on any torus directly from its
-- original local generators. The printed type includes both (a) and (b).
section
variable {d L : ℕ} (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ) (J h β κ ε : ℝ)
  {I : Type} [Fintype I] (P : I → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
#check interior_updates_and_common_evolution (torusShell d L hL j R) J h β κ
  (cutPerturbation (torusDepth j) R P K ε) hk
  (cutPerturbation_gkls (torusDepth j) R P K ε he hK)
end
