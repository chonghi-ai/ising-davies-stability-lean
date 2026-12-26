import BDPinningDefs

/-! # Susceptibility from full-torus comparison and summable lattice correlations

The two literature inputs concern the same lattice function C. The summation
is over displacement vectors, with exactly one residue class per target.
No susceptibility estimate for a frozen subsystem is assumed here.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


def bdRow {U : Type} [Fintype U] [DecidableEq U] (p : Spin U → ℝ) (i : U) : ℝ :=
  ∑ j, ∑ x, p x * spinSign (x i) * spinSign (x j)

variable {d L : ℕ}

def latticeTarget (hl : 3 ≤ L) (i : ↥(bdAll d L)) (z : Fin d → ℤ) : ↥(bdAll d L) :=
  ⟨fun k =>
    let r := ((i.val k).val : ℤ) + z k
    have hp : 0 < (L : ℤ) := by omega
    ⟨(r % (L:ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg r hp.ne')).mpr (Int.emod_lt_of_pos r hp)⟩,
    Finset.mem_univ _⟩

theorem latticeTarget_iff (hl : 3 ≤ L) (i j : ↥(bdAll d L)) (z : Fin d → ℤ) :
    latticeTarget hl i z = j ↔
    ∀ k, Int.ModEq (L:ℤ) (z k) (((j.val k).val : ℤ) - (i.val k).val) := by
  have hp : 0 < (L : ℤ) := by omega
  have hv (k : Fin d) : (((latticeTarget hl i z).val k).val : ℤ) =
      (((i.val k).val : ℤ) + z k) % L :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have hj (k : Fin d) : ((j.val k).val : ℤ) % L = (j.val k).val :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.mpr (j.val k).isLt)
  have he (k : Fin d) :
      Int.ModEq (L:ℤ) (z k) (((j.val k).val : ℤ) - (i.val k).val) ↔
      Int.ModEq (L:ℤ) (((i.val k).val : ℤ) + z k) (j.val k).val := by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,sub_sub]
  constructor
  · intro h k
    apply (he k).mpr
    unfold Int.ModEq
    rw [hj,← hv,h]
  intro h
  apply Subtype.ext
  funext k
  apply Fin.ext
  have hh := (he k).mp (h k)
  unfold Int.ModEq at hh
  rw [hj,← hv] at hh
  exact Int.ofNat_inj.mp hh

def periodisedTwoPoint (C : (Fin d → ℤ) → ℝ) (hl : 3 ≤ L) (i j : ↥(bdAll d L)) : ℝ :=
  ∑' z : (latticeTarget hl i) ⁻¹' {j}, C z.val

/-- The zero-field two-point function is nonnegative and summable in the
subcritical regime. The analytic input is the summability assertion. -/
def ABFSummable (C : (Fin d → ℤ) → ℝ) : Prop := Summable C

/-- Pointwise LPS comparison, at one fixed coupling and temperature. -/
def LPSInput (d : ℕ) (J β : ℝ) (C : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ L, ∀ hl : 3 ≤ L, ∀ i j : ↥(bdAll d L),
    (∑ x, inducedZeroLaw J (bdAll d L) β x * spinSign (x i) * spinSign (x j)) ≤
      periodisedTwoPoint C hl i j

theorem periodised_sum (C : (Fin d → ℤ) → ℝ) (habf : ABFSummable C)
    (hl : 3 ≤ L) (i : ↥(bdAll d L)) :
    ∑ j, periodisedTwoPoint C hl i j = ∑' z, C z := by
  unfold ABFSummable at habf
  have h := (habf.hasSum.tsum_fiberwise (latticeTarget hl i)).tsum_eq
  rw [tsum_fintype] at h
  exact h

theorem bdRow_le_lattice (J β : ℝ) (C : (Fin d → ℤ) → ℝ) (habf : ABFSummable C)
    (hlps : LPSInput d J β C) (hl : 3 ≤ L) (i : ↥(bdAll d L)) :
    bdRow (inducedZeroLaw J (bdAll d L) β) i ≤ ∑' z, C z := by
  rw [← periodised_sum C habf hl i]
  unfold bdRow
  exact Finset.sum_le_sum fun j _ => hlps L hl i j

end
end IsingStability.Stopped
