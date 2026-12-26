import ClockGridSplit

/-! # A single uniform real seed for countable compatible towers -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

abbrev Seed := Set.Ico (0 : ℝ) 1

variable {X : Type} {p : X → ℝ} (b : Bins p 1)

def Bins.draw (t : Seed) := (b.hit t.val t.property.1 t.property.2).exists.choose

theorem Bins.draw_iff (t : Seed) (x : X) :
    b.draw t = x ↔ b.lo x ≤ t.val ∧ t.val < b.lo x + p x := by
  have h := b.hit t.val t.property.1 t.property.2
  exact ⟨fun he => he ▸ (show b.lo (b.draw t) ≤ t.val ∧ t.val < b.lo (b.draw t) + p (b.draw t)
    from h.exists.choose_spec),fun hx => h.unique h.exists.choose_spec hx⟩

theorem Bins.positive (t : Seed) : 0 < p (b.draw t) := by
  have h := (b.draw_iff t _).mp rfl
  exact pos_of_lt_add_right (h.1.trans_lt h.2)

structure Tower where
  A : ℕ → Type
  count : ∀ n, Countable (A n)
  wt : ∀ n, A n → ℝ
  pos : ∀ n, 0 ≤ wt n
  total : ∀ n, HasSum (wt n) 1
  down : ∀ n, A (n+1) → A n
  push : ∀ n, pushMass (down n) (wt (n+1)) = wt n

namespace Tower
variable (T : Tower)

def split (n : ℕ) (x : T.A n) :
    Bins (fun y : {y // T.down n y = x} => T.wt (n+1) y.val) (T.wt n x) := by
  let _ := T.count (n+1)
  exact bins ((T.total _).summable.subtype _) (fun y => T.pos _ y.val) (congrFun (T.push n) x)

def part : ∀ n, Bins (T.wt n) 1
  | 0 => by
    let _ := T.count 0
    exact bins (T.total 0).summable (T.pos 0) (T.total 0).tsum_eq
  | n+1 => refineBins (part n) (T.down n) (T.split n)

def draw (n : ℕ) := (T.part n).draw

theorem compatible (n : ℕ) (t : Seed) : T.down n (T.draw (n+1) t) = T.draw n t := by
  let y := T.draw (n+1) t
  have h := slot_inside (T.part n) (T.down n) (T.split n) y
  have hy := ((T.part (n+1)).draw_iff t y).mp rfl
  exact ((T.part n).draw_iff t _).mpr ⟨h.1.trans hy.1,hy.2.trans_le h.2⟩ |>.symm

theorem uniform (n : ℕ) (x : T.A n) :
    ∃ a : ℝ, 0 ≤ a ∧ a + T.wt n x ≤ 1 ∧
      ∀ t : Seed, T.draw n t = x ↔ t.val ∈ Set.Ico a (a + T.wt n x) :=
  ⟨_,((T.part n).bounds x).1,((T.part n).bounds x).2,fun t => (T.part n).draw_iff t x⟩
end Tower

end ClockGrid
end
end IsingStability.Stopped

