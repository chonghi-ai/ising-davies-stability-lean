import CoverLoad
import ZeroBath
import ZeroBathCapacity

/-! # The actual commuting cover and arbitrary perturbations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology


open scoped Classical
variable {d L : ℕ} {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {i // P a i})) [∀ a, DecidablePred (P a)]
    (J h β ε ν : ℝ) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : 0 ≤ ε) (hK : ∀ j, IsGKLS (K j)) (hw : StrengthBound P (perturbWeight P K) ν)

def coverCeiling (d : ℕ) (ε ν : ℝ) := (↑(2*d+1):ℝ)*2 + ε*ν

def coverHalf (d : ℕ) (T : ℝ) : Prop :=
  let x := Real.exp (-T/2)
  2*x-(2*x-x^2)/(↑(2*(2*d+1)):ℝ) ≤ 1/2

theorem cover_site_bound (i : TorusSite d L) (hL : 3 ≤ L) (hj : 0 < J)
    (T : ℝ) (ht : 0 ≤ T) (hs : coverHalf d T) :
    (∀ x ∈ diamondBall (flowLinear (torusSiteGen J h 0 0 i) T - zeroBathLimit J h i), x ≤ 1/2) ∧
    diamondSize (flowLinear (torusSiteGen J h 0 0 i) T - zeroBathLimit J h i) ≤ 1/2 := by
  have hu : diamondSize (flowLinear (torusSiteGen J h 0 0 i) T - zeroBathLimit J h i) ≤ 1/2 :=
    (zeroBath_diamond_torus J h i hL hj T ht).trans_le hs
  refine ⟨?_,hu⟩
  intro x hx
  exact ((zeroBath_diamond_max J h i T ht).2 hx).trans
    ((zeroBath_diamond_exact J h i T ht).symm.trans_le hu)

theorem cover_fintype {U : Type} {K : EndBlock U} {f g : Fintype U}
    (hp : @IsGKLS U f K) : @IsGKLS U g K := by
  rw [Subsingleton.elim g f]
  exact hp

include hl hb he hK hw in
theorem cover_instance (hj : 0 < J) (hn : 0 ≤ ν) (k : ℕ)
    (hk : ∀ j, (Finset.univ.filter (P j)).card ≤ k)
    (T : ℝ) (ht : 0 ≤ T) (hs : coverHalf d T) :
    LocalCover (fun j i => i ∈ closedNbr j) P (torusSiteGen J h 0 0) (torusSiteGen J h β 0)
      (fun j => ε • onSupport (P j) (K j)) (2*d+1) (max (2*d+1) k)
      T (coverCeiling d ε ν) (coverBudget d J h β ε ν) where
  refSite i := by
    obtain ⟨D,hD,hd⟩ := torusSiteGen_local J h 0 0 le_rfl i
    exact ⟨D,cover_fintype hD,hd⟩
  newSite i := by
    obtain ⟨D,hD,hd⟩ := torusSiteGen_local J h β 0 le_rfl i
    exact ⟨D,cover_fintype hD,hd⟩
  extra j := ⟨ε • K j, .scale he (hK j), by
    apply LinearMap.ext
    intro M
    ext x y
    rfl⟩
  covers i := Finset.mem_insert_self _ _
  size i := by
    have e : (Finset.univ.filter fun k => k ∈ closedNbr i) = closedNbr i := by ext; simp
    rw [e,closedNbr_card hl]
  incidence i := (cover_incidence hl i).le
  locality j := (hk j).trans (le_max_right _ _)
  commute := zeroBath_comm J h
  bulk := zeroBath_bulk J h
  relax i := ⟨zeroBathLimit J h i,zeroBath_tendsto J h i,
    cover_site_bound J h i hl hj T ht hs⟩
  reference i := by
    apply le_trans _ ((cover_strength J h 0 hl i).trans (le_add_of_nonneg_right (mul_nonneg he hn)))
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by by_cases hh : i ∈ closedNbr j <;> simp [hh])
  target i := add_le_add (cover_strength J h β hl i) (cover_extra P K ε ν he hK hw i)
  change := cover_total_change P K J h β ε ν hl hj.le hb he hK hw

end
end IsingStability.Stopped
