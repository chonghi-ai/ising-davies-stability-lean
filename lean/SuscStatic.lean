import SuscBlock
import AuditClockGap

/-! # Static tests for arbitrarily small actual torus gaps -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


open Filter Topology
variable {d L : ℕ} {J β : ℝ}

def BlockDiverges (d : ℕ) (J β : ℝ) :=
  ∀ B : ℝ, 0 < B → ∃ L : ℕ, 3 ≤ L ∧ ∃ A : Finset (TorusSite d L),
    B * A.card < second J β A

def ChiDiverges (d : ℕ) (J β : ℝ) :=
  ∀ B : ℝ, 0 < B → ∃ L : ℕ, 3 ≤ L ∧ B < chi d L J β

def Ordered (d : ℕ) (J β : ℝ) :=
  ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, ∃ L : ℕ, 3 ≤ L ∧ ∃ A : Finset (TorusSite d L),
    n ≤ A.card ∧ m * A.card ≤ absolute J β A

theorem chi_blocks (hs : ChiDiverges d J β) : BlockDiverges d J β := by
  intro B hB
  obtain ⟨L,hl,h⟩ := hs B hB
  refine ⟨L,hl,Finset.univ,?_⟩
  rw [chi,lt_div_iff₀ (volume_pos hl d),volume_card] at h
  rw [Finset.card_univ]
  exact h

theorem abs_gap (hl : 3 ≤ L) (A : Finset (TorusSite d L)) {m : ℝ}
    (hm : 0 < m) (ha : A.Nonempty) (h : m * A.card ≤ absolute J β A) :
    mswSpectralGap d L (β*J) ≤ 1 / (m^2 * A.card) := by
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have hg := (msw_gap_least d hl J β).1.1
  have hs := (pow_le_pow_left₀ (mul_pos hm hn).le h 2).trans (square_le J β A)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hn
  rw [one_mul,mul_assoc (mswSpectralGap d L (β*J)),mul_assoc (m^2),
    ← pow_two,← mul_pow]
  exact (mul_le_mul_of_nonneg_left hs hg.le).trans (block_bound hl J β A)

theorem ordered_blocks (hs : Ordered d J β) : BlockDiverges d J β := by
  obtain ⟨m,hm,h⟩ := hs
  intro B hB
  obtain ⟨n,hn⟩ := exists_nat_gt (B/m^2)
  obtain ⟨L,hl,A,ha,he⟩ := h n
  have hu : B/m^2 < (A.card : ℝ) := hn.trans_le (by exact_mod_cast ha)
  have hp : 0 < (A.card : ℝ) := (div_pos hB (pow_pos hm 2)).trans hu
  have hb := (div_lt_iff₀ (pow_pos hm 2)).mp hu
  refine ⟨L,hl,A,lt_of_lt_of_le ?_ ((pow_le_pow_left₀ (mul_pos hm hp).le he 2).trans
    (square_le J β A))⟩
  nlinarith only [mul_lt_mul_of_pos_right hb hp]

theorem small_gap (hs : BlockDiverges d J β) : ArbitrarilySmallGap d (β*J) := by
  intro ε hε
  obtain ⟨L,hl,A,ha⟩ := hs (1/ε) (by positivity)
  rw [one_div,inv_mul_lt_iff₀ hε] at ha
  have hp : 0 < second J β A := pos_of_mul_pos_right
    (lt_of_le_of_lt (Nat.cast_nonneg _) ha) hε.le
  exact ⟨L,hl,lt_of_mul_lt_mul_right ((block_bound hl J β A).trans_lt ha) hp.le⟩

theorem polylog_chi_bound (hd : 0 < d) {κ : ℝ} (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hk : 0 ≤ κ) (hp : HasPolyTime d (gibbsHalfTime d J 0 β κ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L → ∀ A : Finset (TorusSite d L),
      second J β A ≤ C * A.card := by
  obtain ⟨c,hc,hu⟩ := polylog_uniform_gap hd J β κ hJ hb hk hp
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro L hl A
  have hn : 0 ≤ second J β A :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (gibbsProb_pos _ _ _ _).le (sq_nonneg _)
  rw [le_inv_mul_iff₀ hc]
  exact (mul_le_mul_of_nonneg_right (hu L hl) hn).trans (block_bound hl J β A)

end Susc
end
end IsingStability.Stopped


