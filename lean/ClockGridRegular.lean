import ClockGridLimits

/-! # Real right-limit interpolation, locally constant on half-open intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

variable {A : Type} {g : Time → ℕ} {f : Time → A} (hg : Monotone g)
    (he : ∀ a b, g a = g b → f a = f b)
include hg he

theorem right_spec (x : ℝ) (hx : 0 ≤ x) :
    ∃ r, x < r ∧ ∀ q, x < stamp q → stamp q < r → f q = right hg he x hx :=
  (right_flat hg he x hx).choose_spec

theorem right_eq {x : ℝ} (hx : 0 ≤ x) {a : A} {r : ℝ} (hr : x < r)
    (ha : ∀ q, x < stamp q → stamp q < r → f q = a) : right hg he x hx = a := by
  obtain ⟨u,hu,hs⟩ := right_spec hg he x hx
  obtain ⟨q,hq,hm⟩ := between_times hx (lt_min hr hu)
  exact (hs q hq (lt_min_iff.mp hm).2).symm.trans (ha q hq (lt_min_iff.mp hm).1)

theorem right_piece (x : ℝ) (hx : 0 ≤ x) : ∃ r, x < r ∧
    ∀ y (hy : x ≤ y), y < r → right hg he y (hx.trans hy) = right hg he x hx := by
  obtain ⟨r,hr,hs⟩ := right_spec hg he x hx
  exact ⟨r,hr,fun _ hy hu => right_eq hg he _ hu (fun q hq => hs q (hy.trans_lt hq))⟩

theorem left_piece (x : ℝ) (hx : 0 < x) : ∃ (a : A) (l : ℝ), 0 ≤ l ∧ l < x ∧
    ∀ y (hy : 0 ≤ y), l < y → y < x → right hg he y hy = a := by
  obtain ⟨a,l,hl,hu,hs⟩ := left_flat hg he x hx
  exact ⟨a,l,hl,hu,fun _ hy hv hw => right_eq hg he _ hw (fun q hq => hs q (hv.trans hq))⟩

omit hg he in
theorem seq_count {n : ℕ} (u : ℕ → Time) (h : ∀ i, i < n → u i ≤ u (i+1))
    (hv : ∀ i, i < n → f (u i) ≠ f (u (i+1)))
    (hg : Monotone g) (he : ∀ a b, g a = g b → f a = f b) :
    g (u 0) + n ≤ g (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega)) (fun i hi => hv i (by omega))
    have h2 := lt_of_le_of_ne (hg (h n (Nat.lt_succ_self n))) (fun eq => hv n (Nat.lt_succ_self n) (he _ _ eq))
    omega

end ClockGrid
end
end IsingStability.Stopped

