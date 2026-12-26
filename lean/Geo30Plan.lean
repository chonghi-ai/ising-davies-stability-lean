import Geo30Arc

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L m n i k : ℕ}

def width (m : ℕ) := m.sqrt / 8
def off (m i : ℕ) := i * width m

theorem width_pos (hm : 256 ≤ m) : 0 < width m := by
  have := Nat.le_sqrt.mpr (show 16*16 ≤ m by omega)
  unfold width
  omega

theorem budget (hi : i < m.sqrt) : 8*(off m i + width m) ≤ m := by
  have hl : i+1 ≤ m.sqrt := hi
  have hw : 8*width m ≤ m.sqrt := Nat.mul_div_le _ _
  refine le_trans ?_ (Nat.sqrt_le m)
  refine le_trans ?_ (Nat.mul_le_mul hl hw)
  unfold off
  exact le_of_eq (by ring)

theorem successive (h : i < k) : off m i + width m ≤ off m k := by
  rw [off,off,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

def Split (I : Finset (TorusSite d L)) (j : Fin d) (m : ℕ) : Prop :=
  ∃ X Y : ℕ → Finset (TorusSite d L),
    (∀ i < m.sqrt, X i ⊆ I ∧ Y i ⊆ I ∧ Disjoint (X i) (Y i) ∧
      (∀ x ∈ X i, ∀ y ∈ Y i, width m ≤ torusDepth x y) ∧
      Arc (I \ X i) j (3*m/4) ∧ Arc (I \ Y i) j (3*m/4)) ∧
    (∀ i k, i < k → k < m.sqrt → ∀ x ∈ I, x ∉ X i → x ∉ Y i → x ∉ X k → x ∉ Y k → False)

end
end IsingStability.Stopped.Geo
