import PhysicalSplit
import PositiveStep
import BlockFlow
import PositiveBlockFlow

/-!
# Positivity of the killed dynamics in Lemma 4.6

The common generator has a positive corrected step on the full matrix space.
Compress it onto the shared labels and lift the correction to both core indices.
For each interior update, the scalar shift and correction absorb the loss term.
No assumption on the relative order of the two thresholds is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {C S I W : Type} [Fintype C] [Fintype S] [Fintype I] [Fintype W]
  (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)

omit [Fintype W] in
theorem killedGen_apply (D : (S → Block W) →ₗ[ℝ] (S → Block W))
    (y : Good C S → Block W) (i : Good C S) :
    killedGen p put D y i = liftCore (C × C) D y i +
      ∑ j, (pairGain (p j) (put j) (push incl y) (incl i) - y i) := by
  change jointGen p put D y (incl i) = _
  simp only [joint_apply, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, push_get incl_injective]

private theorem loss_shift {ε : ℝ} (hε : 0 < ε) :
    0 ≤ ε + 1 / ε - 1 := by
  rcases le_total ε 1 with he | he
  · have h : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa using he)
    linarith
  · linarith [one_div_pos.mpr hε]

private theorem update_corrected {M N : Block W} (hm : psd M) (hn : psd N)
    {ε : ℝ} (hε : 0 < ε) :
    psd (M - N + ε • N + (1 / ε) • N) := by
  have heq : M - N + ε • N + (1 / ε) • N = M + (ε + 1 / ε - 1) • N := by
    rw [sub_smul, add_smul, one_smul]
    abel
  rw [heq]
  exact psd_add hm (psd_smul (loss_shift hε) hn)

variable [DecidableEq S] (H : EndBlock (S × W))

omit [Fintype C] in
/-- An arbitrary corrected step on the common register descends to each
good block, even when its correction does not preserve the diagonal subspace. -/
private theorem corrected_lift (B : EndBlock (S × W)) (c : ℝ)
    (ε : ℝ) (hB : ∀ M, psd M → psd (H M + ε • B M + (c / ε) • M))
    (y : Good C S → Block W) (hy : ∀ i, psd (y i)) (i : Good C S) :
    psd (liftCore (C × C) (restrictedGen H) y i +
      ε • liftCore (C × C) (restrictedGen B) y i + (c / ε) • y i) := by
  let z : S → Block W := fun s => y (i.1,s)
  have h := read_psd (hB (packBlocks z) (pack_psd (fun s => hy (i.1,s)))) i.2
  rw [map_add, map_add, map_smul, map_smul, read_pack] at h
  exact h

private theorem combine_shift {V : Type} [AddCommGroup V] [Module ℝ V]
    (x b z : V) (f : I → V) (c ε : ℝ) :
    x + (∑ j, f j) + ε • (b + ∑ _ : I, z) + ((c + ∑ _ : I, (1 : ℝ)) / ε) • z =
    (x + ε • b + (c / ε) • z) +
      ∑ j, (f j + ε • z + (1 / ε) • z) := by
  simp only [smul_add, Finset.smul_sum, add_mul, div_eq_mul_inv, Finset.sum_mul, add_smul,
    Finset.sum_smul, Finset.sum_add_distrib]
  abel

theorem killedGen_positiveStep
    (hp : ∀ i x, p i x ∈ Set.Icc 0 1) (hg : IsGKLS H) :
    ∃ (B : (Good C S → Block W) →ₗ[ℝ] (Good C S → Block W)) (c : ℝ),
      ∀ ε : ℝ, 0 < ε → ∀ y, (∀ i, psd (y i)) → ∀ i,
        psd (killedGen p put (restrictedGen H) y i + ε • B y i + (c / ε) • y i) := by
  classical
  obtain ⟨B,c,hB⟩ := hg.positiveStep
  refine ⟨liftCore (C × C) (restrictedGen B) + ∑ _ : I, LinearMap.id,
    c + ∑ _ : I, (1 : ℝ), ?_⟩
  intro ε hε y hy i
  have hgain (j : I) : psd (pairGain (p j) (put j) (push incl y) (incl i)) :=
    pairGain_pos (psd_cone W) (p j) (hp j) (put j) (push_pos (psd_cone W) incl hy) (incl i)
  have hsum : psd (∑ j, (pairGain (p j) (put j) (push incl y) (incl i) - y i +
      ε • y i + (1/ε) • y i)) :=
    cone_sum (psd_cone W) _ _ (fun j => update_corrected (hgain j) (hy i) hε)
  have h := psd_add (corrected_lift H B c ε (hB ε hε) y hy i) hsum
  simp only [killedGen_apply, LinearMap.add_apply, sum_at, Pi.add_apply,
    Finset.sum_apply, LinearMap.id_apply]
  rw [combine_shift]
  exact h

theorem killedFlow_pos
    (hp : ∀ i x, p i x ∈ Set.Icc 0 1) (hg : IsGKLS H)
    (t : ℝ) (ht : 0 ≤ t) (y : Good C S → Block W)
    (hy : ∀ i, psd (y i)) (i : Good C S) :
    psd (blockFlow (killedGen p put (restrictedGen H)) t y i) :=
  blockFlow_pos _ (killedGen_positiveStep p put H hp hg) t ht y hy i

end
end IsingStability.Stopped
