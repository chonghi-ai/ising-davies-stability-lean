import SlabBounds

/-! # Proposition 8.3 for every choice of odd widths and ambient tori -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {n N : ℕ} (d : ℕ) (J β κ : ℝ) (hd : 0 < d)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

/-- The torus side can be chosen separately for each width. -/
def slabExpProfile (d : ℕ) (J β κ : ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C ζ γ : ℝ, 0 < C ∧ 0 ≤ ζ ∧ 0 < γ ∧ ∀ n, 1 ≤ n → ∀ t : ℝ, 0 ≤ t →
    regionD J (2*J) β κ (slabArea d (S n) n) t ≤
      C * ((slabArea d (S n) n).card : ℝ)^ζ * Real.exp (-γ*t)

variable (hm : 0 < slabMStar d J β)
include hd hJ hb hk hm

theorem slab_no_exp (S : ℕ → ℕ) (hS : ∀ n, 1 ≤ n → 2*n+5 ≤ S n) :
    ¬slabExpProfile d J β κ S := by
  refine thin_no_exp d (slabMStar d J β) hm (fun n => (slabArea d (S n) n).card)
    (fun n => regionD J (2*J) β κ (slabArea d (S n) n))
    (fun n hn => (slabArea_card d (hS n hn)).le) ?_
  intro n hn
  obtain ⟨h1,h2⟩ := slab_paper d J β κ hd hJ hb hk (hS n hn)
  exact h2.trans h1

theorem proposition_83 :
    (∀ n N : ℕ, 1 ≤ n → 2*n+5 ≤ N →
      let A := slabArea d N n
      let T := thinTime d n
      2 * frozenWorst J (2*J) β A T ≤ regionD J (2*J) β κ A T ∧
      2 * slabMStar d J β - (1/2:ℝ)^n ≤ 2 * frozenWorst J (2*J) β A T) ∧
    (∀ S : ℕ → ℕ, (∀ n, 1 ≤ n → 2*n+5 ≤ S n) → ¬slabExpProfile d J β κ S) ∧
    (∀ n N : ℕ, 1 ≤ n → 2*n+5 ≤ N → (1/2:ℝ)^n ≤ slabMStar d J β →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ ε^k < slabMStar d J β} k ∧
        (((2*n+1 : ℕ):ℝ)+1)/(32*((d:ℝ)+1)*k) <
          closedHit (regionD J (2*J) β κ (slabArea d N n)) ε) := by
  refine ⟨fun _ _ _ hN => slab_paper d J β κ hd hJ hb hk hN,
    slab_no_exp d J β κ hd hJ hb hk hm,?_⟩
  intro n N _ hN
  obtain ⟨h1,h2⟩ := slab_paper d J β κ hd hJ hb hk hN
  exact thin_region_paper J (2*J) β κ (slabArea d N n) (by omega) hJ hb hk d n _
    hm (h2.trans h1)

omit hm in
theorem slab_odd_width (L : ℕ) (ho : Odd L) (hL : 3 ≤ L) (hN : L+4 ≤ N) :
    let n := (L-1)/2
    let T := ((L:ℝ)+1)/(32*((d:ℝ)+1))
    1 ≤ n ∧ L = 2*n+1 ∧
    2 * frozenWorst J (2*J) β (slabArea d N n) T ≤ regionD J (2*J) β κ (slabArea d N n) T ∧
    2 * slabMStar d J β - (1/2:ℝ)^n ≤ 2 * frozenWorst J (2*J) β (slabArea d N n) T := by
  obtain ⟨n,rfl⟩ := ho
  dsimp only
  rw [show (2*n+1-1)/2 = n by omega,← thinTime_width]
  exact ⟨by omega,rfl,slab_paper d J β κ hd hJ hb hk (by omega)⟩

end
end IsingStability.Stopped

