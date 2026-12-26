import SpeedBound
import SpeedGeometry
import InitialPair

/-!
# Lemma 4.8. Finite speed, with exact-length refinements

The probability of leaving the open ball of radius ℓ is bounded at
every admissible grid. For ℓ = 0 this event is the whole space.
The backward bound saves a factor of 2d at every positive distance.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S E V : Type} [Fintype V] {d n : ℕ} {g : ShellGraph C S E}

structure FiniteSpeed (G : SpeedGeometry g (2*d)) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (T : ℝ) (n : ℕ) (j : C) : Prop where
  forward : ∀ ℓ : ℕ, wordEvent (tossMass V s (T/n)) n
    (fun a => farFrom G.dist (.inl j) ℓ (infection g ψ s a {.inl j})) ≤ speedTheta d ℓ T
  backward : ∀ (k : C) (ℓ : ℕ), wordEvent (tossMass V s (T/n)) n
    (fun a => farFrom G.dist (.inl k) ℓ (backCone g ψ s a {.inl k})) ≤ speedTheta d ℓ T
  binomial : ∀ (rev : Bool) (x : C ⊕ S) (ℓ : ℕ),
    wordEvent (tossMass V s (T/n)) n (scanFar G ψ s rev x ℓ) ≤ speedBin (2*d) rev n ℓ (T/n)
  first_term : ∀ (rev : Bool) (x : C ⊕ S) (ℓ : ℕ),
    wordEvent (tossMass V s (T/n)) n (scanFar G ψ s rev x ℓ) ≤ speedTerm d ℓ T
  backward_gain : ∀ (x : C ⊕ S) (ℓ : ℕ), wordEvent (tossMass V s (T/n)) n
    (fun a => farFrom G.dist x (ℓ+1) (backCone g ψ s a {x})) ≤
      speedTerm d (ℓ+1) T / (↑(2*d):ℝ)

/-- The bound only needs the degree, one-edge distance control and the
finite marked word law. No comparison-chain relaxation is assumed. -/
theorem finite_speed_ordered_paths (G : SpeedGeometry g (2*d)) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hd : 0 < d) (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (hsize : (Fintype.card V:ℝ)*(T/n) ≤ 1) (j : C) :
    FiniteSpeed G ψ s T n j := by
  have hb (rev : Bool) (x : C ⊕ S) (ℓ : ℕ) :=
    scanFar_binomial G ψ s hs h1 (T/n) (by positivity) hsize rev x n ℓ
  have ht (rev : Bool) (x : C ⊕ S) (ℓ : ℕ) :=
    (hb rev x ℓ).trans (speedBin_le_term d rev n ℓ T hT hd)
  exact {
    forward := fun ℓ => (ht false (.inl j) ℓ).trans (speedTerm_le_theta d ℓ T hT)
    backward := fun k ℓ => (ht true (.inl k) ℓ).trans (speedTerm_le_theta d ℓ T hT)
    binomial := hb
    first_term := ht
    backward_gain := fun x ℓ => (hb true x (ℓ+1)).trans (speedBin_back_le d n ℓ T hT hd) }

/-- The target graph, embedding, thresholds and per-site time step in §4.
Neither the marks nor the torus size are changed during the induction. -/
theorem torus_finite_speed_ordered_paths {d L b : ℕ} (hd : 0 < d)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (hsize : ((b^d : ℕ):ℝ)*(T/n) ≤ 1) :
    let G := torusSpeedGeometry (by omega) j R
    let ψ := comparisonBallEmbedding j R hb
    let q := torusProb (d := d) (b := b) J h β
    FiniteSpeed G ψ (heatThresholds q) T n (centerCore j R hr) := by
  have hL : 3 ≤ L := by omega
  let q := torusProb (d := d) (b := b) J h β
  exact finite_speed_ordered_paths (torusSpeedGeometry hL j R) (comparisonBallEmbedding j R hb)
    (heatThresholds q) (heatThresholds_bounds _ (torusProb_mem J h β)) (heatThresholds_one _)
    hd T hT n (by rw [torusSite_card]; exact hsize) (centerCore j R hr)

end
end IsingStability.Stopped
