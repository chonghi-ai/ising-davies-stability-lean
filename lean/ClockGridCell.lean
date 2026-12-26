import ClockTripleRefine

/-! # Exact half-open cells for a countable law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

variable {X : Type} (p : X → ℝ) (f : X → ℕ) (n : ℕ)
def below : ℝ := ∑' x, if f x < n then p x else 0

theorem below_sum (hp : Summable p) : Summable (fun x => if f x < n then p x else 0) := by
  exact (hp.indicator {x | f x < n}).congr (fun x => by simp [Set.indicator])

theorem below_step (hp : Summable p) :
    below p f (n+1) = below p f n + ∑' x, if f x = n then p x else 0 := by
  have hf : Summable (fun x => if f x = n then p x else 0) := by
    exact (hp.indicator {x | f x = n}).congr (fun x => by simp [Set.indicator])
  unfold below
  rw [← (below_sum p f n hp).tsum_add hf]
  refine tsum_congr fun x => ?_
  split_ifs <;> first | omega | simp

theorem below_hit (hp : Summable p) (hf : Function.Injective f) (x : X) :
    below p f (f x + 1) = below p f (f x) + p x := by
  rw [below_step p f _ hp, tsum_eq_single x]
  · simp
  intro y hy
  exact ite_eq_right (hf.ne hy)

theorem below_mono (hp : Summable p) (hn : 0 ≤ p) : Monotone (below p f) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [below_step p f k hp]
  exact le_add_of_nonneg_right (tsum_nonneg fun x => by split <;> [exact hn x; exact le_rfl])

theorem below_le (hp : Summable p) (hn : 0 ≤ p) : below p f n ≤ ∑' x, p x := by
  apply (below_sum p f n hp).tsum_le_tsum _ hp
  intro x
  split <;> [exact le_rfl; exact hn x]

theorem below_surj (hp : Summable p) (hn : 0 ≤ p) (hf : Function.Injective f)
    (t : ℝ) (ht : 0 ≤ t) (hu : t < ∑' x, p x) :
    ∃ x, below p f (f x) ≤ t ∧ t < below p f (f x) + p x := by
  have hex : ∃ n, t < below p f (n+1) := by
    by_contra! h
    refine hu.not_ge (le_of_tendsto hp.hasSum ?_)
    refine .of_forall fun s => ?_
    let m := s.sup f
    have he : ∑ x ∈ s, p x = ∑ x ∈ s, if f x < m+1 then p x else 0 := by
      refine Finset.sum_congr rfl fun x hx => (ite_eq_left ?_).symm
      exact Nat.lt_succ_of_le (Finset.le_sup hx)
    rw [he]
    exact ((below_sum p f (m+1) hp).sum_le_tsum s (fun x _ => by
      split <;> [exact hn x; exact le_rfl])).trans (h m)
  classical
  let k := Nat.find hex
  have hk : t < below p f (k+1) := Nat.find_spec hex
  have hl : below p f k ≤ t := by
    cases hk' : k with
    | zero => simpa [below] using ht
    | succ m => exact not_lt.mp (Nat.find_min hex (m := m) (by change m < k; omega))
  have hx : ∃ x, f x = k := by
    by_contra! no
    rw [below_step p f k hp] at hk
    simp only [no,ite_false,tsum_zero,add_zero] at hk
    exact hk.not_ge hl
  obtain ⟨x,hx⟩ := hx
  exact ⟨x,by rwa [hx],by rwa [← below_hit p f hp hf x,hx]⟩

end ClockGrid
end
end IsingStability.Stopped

