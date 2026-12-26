import RegionBasis
import PauliTwirl
import SiteGKLS

/-! # The minimal support of each nonzero transverse jump -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


open scoped Matrix.Norms.L2Operator Classical

variable {d L : ℕ} (J h : ℝ) (i : TorusSite d L)

def jumpOn (A : Finset (TorusSite d L)) (M : Block (Spin (TorusSite d L))) : Prop :=
  ∀ k ∉ A, ∀ z, spinAd k z M = M

def frequencyJump (w : ℝ) (y : Bool) : Block (Spin (TorusSite d L)) :=
  (if y then pauliY (fullFlip i) (fun σ => σ i) else pauliX (fullFlip i)) *
    freqProj (torusLoss J h i) w

theorem frequencyJump_apply (w : ℝ) (y : Bool) (σ τ : Spin (TorusSite d L)) :
    frequencyJump J h i w y σ τ =
    if fullFlip i σ = τ ∧ torusLoss J h i τ = w then
      (if y then (if σ i then -Complex.I else Complex.I) else 1) else 0 := by
  cases y <;> by_cases he : fullFlip i σ = τ <;> simp [frequencyJump,pauliX,pauliY,rowFlip,freqProj,he]

theorem neighbour_changes_loss (hl : 3 ≤ L) (hJ : J ≠ 0)
    (k : TorusSite d L) (hk : k ∈ torusNbr i) (σ : Spin (TorusSite d L)) :
    torusLoss J h i (fullFlip k σ) ≠ torusLoss J h i σ := by
  have hi : i ≠ k := by rintro rfl; exact torusNbr_loopless hl i hk
  have hs : graphField torusNbr J h i (fullFlip k σ) ≠ graphField torusNbr J h i σ := by
    intro he
    unfold graphField at he
    have hu := mul_left_cancel₀ hJ (add_right_cancel he)
    rw [← Finset.add_sum_erase _ _ hk,← Finset.add_sum_erase _ (fun j => spinSign (σ j)) hk] at hu
    have he' : (∑ j ∈ (torusNbr i).erase k, spinSign (fullFlip k σ j)) =
        ∑ j ∈ (torusNbr i).erase k, spinSign (σ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [fullFlip,(Finset.mem_erase.mp hj).1]
    rw [he'] at hu
    have hq := add_right_cancel hu
    simp [fullFlip,spinSign] at hq
    cases hσ : σ k <;> norm_num [hσ] at hq
  rw [torusLoss,torusLoss,show fullFlip k σ i = σ i by simp [fullFlip,hi]]
  cases σ i <;> simp [isingLoss,hs]

theorem frequencyJump_support (hl : 3 ≤ L) (hJ : J ≠ 0) (w : ℝ)
    (hw : w ∈ Finset.univ.image (torusLoss J h i)) (y : Bool) (A : Finset (TorusSite d L)) :
    jumpOn A (frequencyJump J h i w y) ↔ i ∈ activeSites A := by
  rw [mem_activeSites]
  constructor
  · obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hw
    intro hs k hk
    by_contra hn
    let F := frequencyJump J h i (torusLoss J h i τ) y
    have hp : F (fullFlip i τ) τ ≠ 0 := by
      unfold F
      rw [frequencyJump_apply,ite_eq_left ⟨fullFlip_involutive i τ,rfl⟩]
      cases y <;> cases hσ : τ i <;> simp [fullFlip,hσ]
    rcases Finset.mem_insert.mp hk with rfl|hm
    · have he := congrArg (fun M : Block _ => M (fullFlip k τ) τ) (hs k hn true)
      change spinAd k true F (fullFlip k τ) τ = F (fullFlip k τ) τ at he
      rw [spinAd_Z_apply,ite_eq_right (by simp [fullFlip])] at he
      exact hp (by linear_combination -1/2 * he)
    · have he := congrArg (fun M : Block _ => M (fullFlip i τ) τ) (hs k hn false)
      change spinAd k false F (fullFlip i τ) τ = F (fullFlip i τ) τ at he
      rw [spinAd_X_apply] at he
      apply hp
      rw [← he]
      simp [F,frequencyJump_apply,neighbour_changes_loss J h i hl hJ k hm τ]
  intro hs k hn z
  have hc : k ∉ closedNbr i := fun he => hn (hs he)
  have hi : i ≠ k := by rintro rfl; exact hc (Finset.mem_insert_self _ _)
  ext σ τ
  cases z
  · have he := torusLoss_local J h i (fullFlip k τ) τ
      (fun j hj => by have hjk : j ≠ k := by rintro rfl; exact hc hj
                      simp [fullFlip,hjk])
    rw [spinAd_X_apply,frequencyJump_apply,frequencyJump_apply,fullFlip_comm i k,he,
      show fullFlip k σ i = σ i by simp [fullFlip,hi]]
    simp only [(fullFlip k).injective.eq_iff]
  · rw [spinAd_Z_apply]
    by_cases he : fullFlip i σ = τ
    · have hk : σ k = τ k := by rw [← he]; simp [fullFlip,hi.symm]
      rw [ite_eq_left hk]
    simp [frequencyJump_apply,he]

theorem dephasingJump_support (A : Finset (TorusSite d L)) :
    jumpOn A (pauliZ (fun σ : Spin (TorusSite d L) => σ i)) ↔ i ∈ A := by
  constructor
  · intro hs
    by_contra hn
    let σ : Spin (TorusSite d L) := fun _ => true
    have he := congrArg (fun M : Block _ => M σ σ) (hs i hn false)
    rw [spinAd_X_apply] at he
    norm_num [pauliZ,fullFlip,σ] at he
  intro hi k hk z
  have hn : i ≠ k := by rintro rfl; exact hk hi
  ext σ τ
  cases z
  · rw [spinAd_X_apply]
    by_cases e : σ = τ
    · subst τ
      simp [pauliZ,fullFlip,hn]
    simp [pauliZ,Matrix.diagonal_apply_ne _ e,Matrix.diagonal_apply_ne _ ((fullFlip k).injective.ne e)]
  · rw [spinAd_Z_apply]
    by_cases e : σ = τ
    · subst τ; simp
    simp [pauliZ,Matrix.diagonal_apply_ne _ e]

end
end IsingStability.Stopped

