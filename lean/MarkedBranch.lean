import KilledPositive

/-!
# The deterministic marked update of Lemma 4.6

A single common threshold mark produces a full pair of updated labels.
Restriction to the good labels discards exactly the newly separated pairs.
The finite midpoint average is the good part of the generator's pair gain.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S W : Type} [Fintype C] [Fintype S]
  (p : C × S → ℝ) (put : C × S → Bool → C × S) (u : ℝ)

/-- Apply one mark to both configurations, still retaining bad outcomes. -/
def markedPair (x : Good C S) : Full C S :=
  (put (incl x).1 (decide (u ≤ p (incl x).1)),
   put (incl x).2 (decide (u ≤ p (incl x).2)))

/-- The map denoted by ĝ in the manuscript. -/
def markedGain : (Good C S → Block W) →ₗ[ℝ] (Good C S → Block W) :=
  (restrictBlocks incl).comp (push (markedPair p put u))

/-- On a surviving column the entire exterior matrix passes through. -/
theorem markedGain_atom_good (x z : Good C S) (h : markedPair p put u x = incl z)
    (M : Block W) : markedGain p put u (atom x M) = atom z M := by
  rw [markedGain, LinearMap.comp_apply, push_atom, h]
  funext i
  change atom (incl z) M (incl i) = _
  by_cases he : z = i
  · subst i
    simp [atom_apply]
  · have hf : incl z ≠ incl i := fun hzi => he (incl_injective hzi)
    simp [atom_apply, he, hf]

/-- A single newly separated column vanishes in the survivor branch. -/
theorem markedGain_atom_bad (x : Good C S)
    (h : (markedPair p put u x).1.2 ≠ (markedPair p put u x).2.2) (M : Block W) :
    markedGain p put u (atom x M) = 0 := by
  rw [markedGain, LinearMap.comp_apply, push_atom]
  funext i
  have hn : markedPair p put u x ≠ incl i := fun he => h (by rw [he]; rfl)
  change atom _ M (incl i) = 0
  rw [atom_apply, ite_eq_right hn]

variable [Fintype W]

theorem markedGain_pos {y : Good C S → Block W} (hy : ∀ i, psd (y i)) (i : Good C S) :
    psd (markedGain p put u y i) :=
  push_pos (psd_cone W) (markedPair p put u) hy (incl i)

theorem markedGain_trace_le {y : Good C S → Block W} (hy : ∀ i, psd (y i)) :
    (∑ i, matrixTrace W (markedGain p put u y i)).re ≤ (∑ i, matrixTrace W (y i)).re := by
  classical
  let z := push (markedPair p put u) y
  have ht := congrArg (total _ (matrixTrace W)) (split_output z)
  rw [map_add, total_push, total_push, show z = push (markedPair p put u) y from rfl,
    total_push] at ht
  rw [← total_apply, ← total_apply, ht, Complex.add_re]
  exact le_add_of_nonneg_right (by
    rw [total_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun e _ =>
      psd_trace_nonneg (push_pos (psd_cone W) (markedPair p put u) hy e.val))

def averagedGain : (Good C S → Block W) →ₗ[ℝ] (Good C S → Block W) :=
  (restrictBlocks incl).comp ((pairGain p put).comp (push incl))

omit [Fintype W] in
/-- Exact average with the same midpoint used at both thresholds. -/
theorem markedGain_average (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 1 ∈ s) (hp : ∀ x, p x ∈ s) :
    (∑ x ∈ s, Midpoint.mass s x • markedGain (W := W) p put (Midpoint.mark s x)) =
      averagedGain p put := by
  apply LinearMap.ext
  intro y
  rw [← sum_atom y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sum_at, LinearMap.smul_apply, markedGain, averagedGain, LinearMap.comp_apply,
    push_atom, pairGain_atom]
  simp only [← map_smul (restrictBlocks incl), ← map_sum (restrictBlocks incl)]
  exact congrArg (restrictBlocks incl)
    (Midpoint.joint_average s hs h1 (hp (incl i).1) (hp (incl i).2)
      (fun a b => atom (put (incl i).1 a, put (incl i).2 b) (y i)))

omit [Fintype W] in
/-- Equation (4.5), with the common part acting on the shared register. -/
theorem killedGen_decomposition {I : Type} [Fintype I] (q : I → C × S → ℝ)
    (write : I → C × S → Bool → C × S) (D : (S → Block W) →ₗ[ℝ] (S → Block W)) :
    killedGen q write D = liftCore (C × C) D +
      ∑ i, (averagedGain (q i) (write i) - LinearMap.id) := by
  apply LinearMap.ext
  intro y
  funext i
  simp only [killedGen_apply, LinearMap.add_apply, sum_at, Finset.sum_apply, Pi.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply]
  rfl

end
end IsingStability.Stopped
