import StoppedProbe
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-!
# The shared mark in an interior update

The same threshold mark determines two new spins. Both the one-spin and the
two-spin averages act on any real module, including exterior matrix blocks.
The convention is that true denotes spin +1.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open IsingStability.Pilot
noncomputable section

variable {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

def weighPair (p q : ℝ) (F : Bool → Bool → V) : V :=
  ∑ a : Bool, ∑ b : Bool, markWeight p q a b • F a b

def weigh (p : ℝ) (f : Bool → V) : V :=
  p • f true + (1-p) • f false

theorem weighPair_fst (p q : ℝ) (f : Bool → V) :
    weighPair p q (fun a _ => f a) = weigh p f := by
  simp only [weighPair, Fintype.sum_bool, ← add_smul, markWeight_first]
  rfl

theorem weighPair_snd (p q : ℝ) (f : Bool → V) :
    weighPair p q (fun _ b => f b) = weigh q f := by
  unfold weighPair
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool, ← add_smul, markWeight_second]
  rfl

theorem weighPair_map (L : V →ₗ[ℝ] V') (p q : ℝ) (F : Bool → Bool → V) :
    L (weighPair p q F) = weighPair p q (fun a b => L (F a b)) := by
  simp only [weighPair, map_sum, map_smul]

theorem weigh_map (L : V →ₗ[ℝ] V') (p : ℝ) (f : Bool → V) :
    L (weigh p f) = weigh p (fun a => L (f a)) := by
  simp only [weigh, map_add, map_smul]

theorem weigh_const (p : ℝ) (v : V) : weigh p (fun _ => v) = v := by
  rw [weigh, ← add_smul, add_sub_cancel, one_smul]

/-- Two threshold events are nested. Thus the two individual cumulative masses
and the total mass determine every joint average, even for module-valued tests.
This algebraic identity does not require a positivity hypothesis on the weights. -/
theorem weighPair_of_thresholds {Ω : Type} (s : Finset Ω) (u w : Ω → ℝ)
    (p q : ℝ) (h1 : ∑ x ∈ s, w x = 1)
    (hp : (∑ x ∈ s, if u x ≤ p then w x else 0) = p)
    (hq : (∑ x ∈ s, if u x ≤ q then w x else 0) = q)
    (F : Bool → Bool → V) :
    (∑ x ∈ s, w x • F (decide (u x ≤ p)) (decide (u x ≤ q))) = weighPair p q F := by
  have hmin : (∑ x ∈ s, if u x ≤ min p q then w x else 0) = min p q := by
    rcases le_total p q with h | h
    · rw [min_eq_left h, hp]
    · rw [min_eq_right h, hq]
  have hmax : (∑ x ∈ s, if u x ≤ max p q then w x else 0) = max p q := by
    rcases le_total p q with h | h
    · rw [max_eq_right h, hq]
    · rw [max_eq_left h, hp]
  have hcell (x : Ω) : w x • F (decide (u x ≤ p)) (decide (u x ≤ q)) =
      ((if u x ≤ min p q then w x else 0) • F true true +
       ((if u x ≤ p then w x else 0) - (if u x ≤ min p q then w x else 0)) • F true false) +
      (((if u x ≤ q then w x else 0) - (if u x ≤ min p q then w x else 0)) • F false true +
       (w x - (if u x ≤ max p q then w x else 0)) • F false false) := by
    by_cases ha : u x ≤ p <;> by_cases hb : u x ≤ q <;>
      simp [le_min_iff, le_max_iff, ha, hb]
  simp only [hcell, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_sub_distrib,
    hmin, hmax, h1, hp, hq, weighPair, Fintype.sum_bool, markWeight]
  ac_rfl

/-! ## One finite mark distribution for a whole family of thresholds

The finite set `s` contains the thresholds and 1. Its elements are the indices
of intervals. The left endpoint is the preceding threshold or zero. A threshold
of zero contributes a harmless zero-weight atom. -/

namespace Midpoint

def top (s : Finset ℝ) : ℝ :=
  (insert 0 s).max' (Finset.insert_nonempty 0 s)

def left (s : Finset ℝ) (x : ℝ) : ℝ := top (s.filter (· < x))

def mass (s : Finset ℝ) (x : ℝ) : ℝ := x - left s x

def mark (s : Finset ℝ) (x : ℝ) : ℝ := (left s x + x) / 2

theorem left_le (s : Finset ℝ) {x : ℝ} (hx : 0 ≤ x) : left s x ≤ x := by
  apply Finset.max'_le _ (Finset.insert_nonempty 0 _) x
  intro y hy
  rcases Finset.mem_insert.mp hy with h | h
  · exact h ▸ hx
  · exact (Finset.mem_filter.mp h).2.le

theorem mass_nonneg (s : Finset ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mass s x :=
  sub_nonneg.mpr (left_le s hx)

theorem mark_mem (s : Finset ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mark s x ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ left s x := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  unfold mark
  constructor
  · linarith [hx.1]
  · linarith [left_le s hx.1, hx.2]

theorem mark_le_iff (s : Finset ℝ) {x p : ℝ} (hx : 0 ≤ x) (hp : p ∈ s) :
    mark s x ≤ p ↔ x ≤ p := by
  unfold mark
  constructor
  · intro h
    by_contra! h'
    have hpx : p ≤ left s x :=
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h'⟩))
    linarith
  · intro h
    linarith [left_le s hx]

theorem sum_mass (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    ∑ x ∈ s, mass s x = top s := by
  induction s using Finset.induction_on_max with
  | empty => simp [top]
  | insert a s h ih =>
    have ha : 0 ≤ a := hs a (Finset.mem_insert_self _ _)
    have hn : a ∉ s := fun hm => lt_irrefl a (h _ hm)
    have ht : top (insert a s) = a := by
      apply (Finset.max'_eq_iff _ _ _).mpr
      constructor
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hxs
        · exact ha
        · exact le_rfl
        · exact (h _ hxs).le
    have hnxt : mass (insert a s) a = a - top s := by
      unfold mass left
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl a), Finset.filter_true_of_mem h]
    have hrest : ∑ x ∈ s, mass (insert a s) x = ∑ x ∈ s, mass s x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold mass left
      rw [Finset.filter_insert, ite_eq_right (not_lt_of_ge (h _ hx).le)]
    rw [Finset.sum_insert hn, hnxt, hrest, ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      sub_add_cancel, ht]

theorem mass_cdf (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) {p : ℝ} (hp : p ∈ s) :
    (∑ x ∈ s, if mark s x ≤ p then mass s x else 0) = p := by
  let t := s.filter (· ≤ p)
  have hsum : (∑ x ∈ s, if mark s x ≤ p then mass s x else 0) =
      ∑ x ∈ t, mass s x := by
    unfold t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [mark_le_iff s (hs x hx) hp]
  have htop : top t = p := by
    apply (Finset.max'_eq_iff _ _ _).mpr
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, le_rfl⟩), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hs _ hp
    · exact (Finset.mem_filter.mp h).2
  have hmass : (∑ x ∈ t, mass s x) = ∑ x ∈ t, mass t x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxp := (Finset.mem_filter.mp hx).2
    have he : s.filter (· < x) = t.filter (· < x) := by
      ext y
      simp only [t, Finset.mem_filter]
      exact ⟨fun ⟨hy, hyx⟩ => ⟨⟨hy, hyx.le.trans hxp⟩, hyx⟩,
        fun ⟨⟨hy, _⟩, hyx⟩ => ⟨hy, hyx⟩⟩
    unfold mass left
    rw [he]
  rw [hsum, hmass, sum_mass t (fun x hx => hs x (Finset.mem_filter.mp hx).1), htop]

theorem mass_total (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1) (h1 : 1 ∈ s) :
    ∑ x ∈ s, mass s x = 1 := by
  rw [sum_mass s (fun x hx => (hs x hx).1)]
  apply (Finset.max'_eq_iff _ _ _).mpr
  refine ⟨Finset.mem_insert_of_mem h1, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact zero_le_one
  · exact (hs _ h).2

theorem joint_average (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 1 ∈ s) {p q : ℝ} (hp : p ∈ s) (hq : q ∈ s) (F : Bool → Bool → V) :
    (∑ x ∈ s, mass s x • F (decide (mark s x ≤ p)) (decide (mark s x ≤ q))) =
      weighPair p q F :=
  weighPair_of_thresholds s (mark s) (mass s) p q (mass_total s hs h1)
    (mass_cdf s (fun x hx => (hs x hx).1) hp) (mass_cdf s (fun x hx => (hs x hx).1) hq) F

end Midpoint
end
end IsingStability.Stopped
