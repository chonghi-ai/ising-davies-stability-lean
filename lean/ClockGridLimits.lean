import ClockGridPath

/-! # Rational samples have local left and right limits at every real time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

abbrev stamp (q : Time) := (asSpan q).val

theorem stamp_mono {q r : Time} : stamp q < stamp r ↔ q < r := Rat.cast_lt

theorem between_times {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ q : Time, x < stamp q ∧ stamp q < y := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  exact ⟨⟨q,Rat.cast_nonneg.mp (hx.trans hq.le)⟩,hq,hq'⟩

variable {A : Type} {g : Time → ℕ} {f : Time → A} (hg : Monotone g)
    (he : ∀ a b, g a = g b → f a = f b)
include hg he

theorem right_flat (x : ℝ) (hx : 0 ≤ x) :
    ∃ a : A, ∃ r, x < r ∧ ∀ q, x < stamp q → stamp q < r → f q = a := by
  obtain ⟨q,hq,_⟩ := between_times hx (lt_add_one x)
  have hex : ∃ k, ∃ u, x < stamp u ∧ g u = k := ⟨_,q,hq,rfl⟩
  classical
  obtain ⟨u,hu,heq⟩ := Nat.find_spec hex
  refine ⟨f u,stamp u,hu,fun v hv hv' => he v u (le_antisymm (hg (stamp_mono.mp hv').le) ?_)⟩
  rw [heq]
  exact Nat.find_min' hex ⟨v,hv,rfl⟩

theorem left_flat (x : ℝ) (hx : 0 < x) :
    ∃ a : A, ∃ l, 0 ≤ l ∧ l < x ∧ ∀ q, l < stamp q → stamp q < x → f q = a := by
  obtain ⟨q,hq,_⟩ := between_times hx.le (lt_add_one x)
  obtain ⟨p,_,hp⟩ := between_times le_rfl hx
  have hex : ∃ k, ∃ u, stamp u < x ∧ g q - g u = k := ⟨_,p,hp,rfl⟩
  classical
  obtain ⟨u,hu,heq⟩ := Nat.find_spec hex
  refine ⟨f u,stamp u,(asSpan u).property,hu,fun v hv hv' => he v u ?_⟩
  have h1 := hg (stamp_mono.mp hv).le
  have h2 := hg (stamp_mono.mp (hv'.trans hq)).le
  have h3 : Nat.find hex ≤ g q - g v := Nat.find_min' hex ⟨v,hv',rfl⟩
  omega

def right (x : ℝ) (hx : 0 ≤ x) : A := (right_flat hg he x hx).choose

end ClockGrid
end
end IsingStability.Stopped

