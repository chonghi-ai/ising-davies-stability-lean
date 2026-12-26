import Free26Embed
import PhaseCube

/-! # Free zero-field correlations on arbitrary finite lattice sets versus the periodic Gibbs state -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

variable {d L : ℕ} {J β K : ℝ}

def periodic (d L : ℕ) : Finset (TorusSite d L × TorusSite d L) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.2 ∈ torusNbr p.1

theorem periodic_mem (i j : TorusSite d L) :
    (i,j) ∈ periodic d L ↔ j ∈ torusNbr i := by simp [periodic]

theorem periodic_field (J β : ℝ) (x : Spin (TorusSite d L)) :
    field (β*J) (periodic d L) x = -β * graphEnergy torusNbr J 0 x := by
  rw [field,periodic,Finset.sum_filter,Finset.sum_product,torus_energy_formula]
  simp only [← Finset.sum_filter,show ∀ i : TorusSite d L,
      Finset.univ.filter (fun j => j ∈ torusNbr i) = torusNbr i from fun i => by ext; simp,
    ← Finset.mul_sum]
  ring

theorem periodic_pair (J β : ℝ) (i j : TorusSite d L) :
    pair (β*J) (periodic d L) i j = corr J β i j := by
  simp only [pair,periodic_field,corr,gibbsProb,gibbsPartition,div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- All oriented nearest-neighbour bonds with both endpoints in B. -/
def bonds (B : Finset (PhaseSite d)) : Finset (↥B × ↥B) :=
  Finset.univ.filter fun p => ∃ k, phaseMove p.1.val k = p.2.val

theorem bonds_mem (B : Finset (PhaseSite d)) (i j : ↥B) :
    (i,j) ∈ bonds B ↔ ∃ k, phaseMove i.val k = j.val := by simp [bonds]

def finiteCorr (K : ℝ) (B : Finset (PhaseSite d)) (x y : PhaseSite d) :=
  if hx : x ∈ B then
    if hy : y ∈ B then pair K (bonds B) ⟨x,hx⟩ ⟨y,hy⟩ else 0
  else 0

theorem finiteCorr_mem {B : Finset (PhaseSite d)} {x y : PhaseSite d}
    (K : ℝ) (hx : x ∈ B) (hy : y ∈ B) :
    finiteCorr K B x y = pair K (bonds B) ⟨x,hx⟩ ⟨y,hy⟩ := by simp [finiteCorr,hx,hy]

theorem finiteCorr_nonneg (hK : 0 ≤ K) (B : Finset (PhaseSite d)) (x y : PhaseSite d) :
    0 ≤ finiteCorr K B x y := by
  unfold finiteCorr
  split_ifs <;> first | exact pair_nonneg hK _ _ _ | exact le_rfl

theorem finiteCorr_one (K : ℝ) (B : Finset (PhaseSite d)) (x y : PhaseSite d) :
    finiteCorr K B x y ≤ 1 := by
  unfold finiteCorr
  split_ifs <;> first | exact pair_le_one K _ _ _ | exact zero_le_one

theorem to_periodic (hK : 0 ≤ β*J) (B : Finset (PhaseSite d)) (x y : PhaseSite d)
    (e : PhaseSite d → TorusSite d L) (he : Set.InjOn e B)
    (hn : ∀ i ∈ B, ∀ j ∈ B, ∀ k, phaseMove i k = j → e j ∈ torusNbr (e i)) :
    finiteCorr (β*J) B x y ≤ corr J β (e x) (e y) := by
  rw [← periodic_pair]
  unfold finiteCorr
  split_ifs with hx hy
  · let p (i : ↥B) := e i.val
    have hi : Function.Injective p :=
      fun i j hij => Subtype.ext (he i.property j.property hij)
    refine pair_subgraph hK hi ?_ _ _
    intro i j h
    obtain ⟨k,hk⟩ := (bonds_mem B i j).mp h
    exact (periodic_mem _ _).mpr (hn _ i.property _ j.property k hk)
  · exact pair_nonneg hK _ _ _
  · exact pair_nonneg hK _ _ _

end Susc.Free
end
end IsingStability.Stopped
