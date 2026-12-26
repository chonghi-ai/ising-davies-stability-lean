import TraceGenerator
import JointGenerator
import ExitRate
import MatrixCone

/-!
# Lemma 4.4, Marginal identities (lem:joint)

In the single-copy chart supplied by Lemma 4.3, C indexes core sites and S
indexes the two shared layers. I indexes the interior updates. W is a basis
index of the one quantum exterior. Only real linearity of the maps is used.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Classical
noncomputable section

variable {C S I W X V : Type} [Fintype C] [Fintype S] [Fintype I] [Fintype W] [Fintype X]
  [AddCommGroup V] [Module ℝ V]

section Marks
variable (p : I → X → ℝ)

/-- A single grid, independent of the current pair and the selected site. -/
def thresholds : Finset ℝ :=
  insert 0 (insert 1 (Finset.univ.image (fun j : I × X => p j.1 j.2)))

theorem thresholds_mem (i : I) (x : X) : p i x ∈ thresholds p := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(i,x), Finset.mem_univ _, rfl⟩))

theorem thresholds_valid (hp : ∀ i x, p i x ∈ Set.Icc 0 1) :
    ∀ t ∈ thresholds p, t ∈ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  simp only [thresholds, Finset.mem_insert, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨j, _, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hp j.1 j.2

/-- The operator used in K agrees on every column with the manuscript's
finite midpoint construction, including repeated and endpoint thresholds. -/
theorem pairGain_midpoints (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (i : I) (put : X → Bool → X) (x : X × X) (v : V) :
    pairGain (p i) put (atom x v) =
      ∑ t ∈ thresholds p, Midpoint.mass (thresholds p) t •
        atom (put x.1 (decide (Midpoint.mark (thresholds p) t ≤ p i x.1)),
              put x.2 (decide (Midpoint.mark (thresholds p) t ≤ p i x.2))) v := by
  rw [pairGain_atom]
  exact (Midpoint.joint_average (thresholds p) (thresholds_valid p hp)
    (by simp [thresholds]) (thresholds_mem p i x.1) (thresholds_mem p i x.2)
    (fun a b => atom (put x.1 a, put x.2 b) v)).symm

end Marks

/-- Both generator identities after splitting the output into G and J.
These are the algebraic input to differentiation in Lemma 4.5. -/
theorem stopped_generator_identities [DecidableEq S] (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (D : (S → V) →ₗ[ℝ] (S → V)) (y : Good C S → V) :
    singleGen p put D (goodLeft C S V y) =
      goodLeft C S V (killedGen p put D y) +
        push Prod.fst (push Subtype.val (exitMap p put D y)) ∧
    singleGen p put D (goodRight C S V y) =
      goodRight C S V (killedGen p put D y) +
        push Prod.snd (push Subtype.val (exitMap p put D y)) := by
  constructor
  · rw [marginal_left, split_joint, map_add, left_embed]
  · rw [marginal_right, split_joint, map_add, right_embed]

section Flux
variable [DecidableEq S]

theorem badSum_good (y : Good C S → V) : badSum (push incl y) = 0 := by
  rw [← sum_atom y]
  simp [map_sum, push_atom, badSum_atom, incl]

theorem badSum_bad (z : Bad C S → V) :
    badSum (push Subtype.val z) = ∑ e, z e := by
  conv_lhs => rw [← sum_atom z]
  simp only [map_sum, push_atom, badSum_atom]
  exact Finset.sum_congr rfl fun e _ => ite_eq_left e.property

theorem badSum_joint (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (D : (S → V) →ₗ[ℝ] (S → V)) (y : Good C S → V) :
    badSum (jointGen p put D y) = ∑ e, exitMap p put D y e := by
  rw [split_joint, map_add, badSum_good, zero_add]
  exact badSum_bad (exitMap p put D y)

end Flux

variable [DecidableEq C] [DecidableEq S]
  (site : I → Sum C S) (p : I → Spin C × Spin S → ℝ)

/-- An exact matrix identity. This sums *all* exit blocks before taking
the trace and makes no assumption of a product input. -/
theorem exit_flux (D : (Spin S → V) →ₗ[ℝ] (Spin S → V)) (y : Good (Spin C) (Spin S) → V) :
    (∑ e, exitMap p (fun i => writeSpin (site i)) D y e) =
      ∑ i, ∑ g, (if (site i).isRight then |p i (g.1.1,g.2) - p i (g.1.2,g.2)| else 0) • y g := by
  rw [← badSum_joint, joint_apply, map_add, badSum_good, zero_add, map_sum]
  exact Finset.sum_congr rfl fun i _ => pairGain_sub_id_exit_sum (p i) (site i) y

abbrev Block (W : Type) := Matrix W W ℂ

theorem psd_cone (W : Type) [Fintype W] : ConeLaws (psd (W := W)) :=
  ⟨psd_zero, psd_add, psd_smul⟩

variable (D : (Spin S → Block W) →ₗ[ℝ] (Spin S → Block W))
  (L : (Spin C × Spin S → Block W) →ₗ[ℝ] (Spin C × Spin S → Block W))

/-- The single-copy column formula to be supplied by Lemma 4.3, with no
reference to pairs, marginals, K, G or J. -/
def InteriorSplit : Prop :=
  ∀ x v, L (atom x v) = liftCore (Spin C) D (atom x v) +
    ∑ i, (weigh (p i x) (fun a => atom (writeSpin (site i) x a) v) - atom x v)

/-- Lemma 4.4 (a), (b), (c) in the generator formulation of Lemma 4.3.
The first three equalities hold for arbitrary complex matrix blocks.
Only the implication in the last conjunct needs positive input blocks. -/
theorem coupled_marginal_identities
    (hp : ∀ i x, p i x ∈ Set.Icc 0 1) (hs : InteriorSplit site p D L)
    (hD : ∀ z, ∑ s, matrixTrace W (D z s) = 0)
    (y : Good (Spin C) (Spin S) → Block W) :
    let K := jointGen p (fun i => writeSpin (site i)) D
    let J := exitMap p (fun i => writeSpin (site i)) D
    L (goodLeft (Spin C) (Spin S) (Block W) y) = push Prod.fst (K y) ∧
    L (goodRight (Spin C) (Spin S) (Block W) y) = push Prod.snd (K y) ∧
    (∑ x, matrixTrace W (K y x)) = 0 ∧
    ((∀ g, psd (y g)) → ∀ e, psd (J y e)) := by
  have h := single_of_columns p (fun i => writeSpin (site i)) D L hs
  subst L
  exact ⟨marginal_left _ _ _ _, marginal_right _ _ _ _, joint_total _ _ _ _ hD y,
    fun hy e => exit_pos _ _ _ (psd_cone W) hp hy e⟩

/-- Semigroup interface for Lemma 4.4. Preservation of the sum of traces
suffices. The derivative of the common evolution is only needed at 0+. -/
theorem coupled_marginal_identities_of_flow
    (hp : ∀ i x, p i x ∈ Set.Icc 0 1) (hs : InteriorSplit site p D L)
    (F : ℝ → (Spin S → Block W) → (Spin S → Block W))
    (hder : ∀ z s i j, HasDerivWithinAt (fun t => F t z s i j) (D z s i j) (Set.Ici 0) 0)
    (htp : ∀ t : ℝ, 0 ≤ t → ∀ z, ∑ s, matrixTrace W (F t z s) = ∑ s, matrixTrace W (z s))
    (y : Good (Spin C) (Spin S) → Block W) :
    let K := jointGen p (fun i => writeSpin (site i)) D
    let J := exitMap p (fun i => writeSpin (site i)) D
    L (goodLeft (Spin C) (Spin S) (Block W) y) = push Prod.fst (K y) ∧
    L (goodRight (Spin C) (Spin S) (Block W) y) = push Prod.snd (K y) ∧
    (∑ x, matrixTrace W (K y x)) = 0 ∧
    ((∀ g, psd (y g)) → ∀ e, psd (J y e)) :=
  coupled_marginal_identities site p D L hp hs (trace_generator_of_flow D F hder htp) y

/-- On a positive input the real trace lost by G is the nonnegative
trace of J. This is a generator identity, without exponentiating G. -/
theorem killed_trace_loss (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    (hD : ∀ z, ∑ s, matrixTrace W (D z s) = 0) (y : Good (Spin C) (Spin S) → Block W)
    (hy : ∀ g, psd (y g)) :
    let G := killedGen p (fun i => writeSpin (site i)) D
    let J := exitMap p (fun i => writeSpin (site i)) D
    (∑ g, matrixTrace W (G y g)) = -(∑ e, matrixTrace W (J y e)) ∧
    (∑ g, matrixTrace W (G y g)).re ≤ 0 := by
  have h := eq_neg_of_add_eq_zero_left
    (trace_balance p (fun i => writeSpin (site i)) D (matrixTrace W) hD y)
  refine ⟨h, ?_⟩
  rw [total_apply, total_apply] at h
  rw [h, Complex.neg_re, Complex.re_sum, neg_nonpos]
  exact Finset.sum_nonneg fun e _ =>
    psd_trace_nonneg (exit_pos p (fun i => writeSpin (site i)) D (psd_cone W) hp hy e)

end
end IsingStability.Stopped
