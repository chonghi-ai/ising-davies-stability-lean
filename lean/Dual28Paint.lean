import Dual28Wall

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A : Finset Bond} {n : ℕ} {i j : ℤ}
def hor (A : Finset Bond) (i j : ℤ) := hit A (pt i j,0)
def ver (A : Finset Bond) (i j : ℤ) := hit A (pt i j,1)

theorem hor_off (h : Touched n A)
    (ho : (n : ℤ) < i ∨ (n : ℤ) < |j|) : hor A i j = false := by
  have hn : (pt i j,0) ∉ A := by
    intro hm
    have hh := h _ hm
    simp only [tip_h,pt_cube,abs_le] at hh
    rcases ho with hi | hj
    · omega
    exact (not_le.mpr hj) (abs_le.mpr (by tauto))
  simp [hor,hit,hn]

theorem ver_off (h : Touched n A)
    (ho : (n : ℤ) < |i|) : ver A i j = false := by
  have hn : (pt i j,1) ∉ A := by
    intro hm
    have hh := h _ hm
    simp only [tip_v,pt_cube] at hh
    exact (not_le.mpr ho) (by tauto)
  simp [ver,hit,hn]

def ray (A : Finset Bond) (j N : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => ray A j N k ^^ hor A (N-1-k) j

def paint (n : ℕ) (A : Finset Bond) (i j : ℤ) :=
  ray A j ((n : ℤ)+1) (((n : ℤ)+1-i).toNat)

theorem paint_right (hi : (n : ℤ) < i) : paint n A i j = true := by
  unfold paint
  rw [show ((n:ℤ)+1-i).toNat = 0 by omega]
  rfl

theorem paint_step (h : Touched n A) (i j : ℤ) :
    paint n A i j = (paint n A (i+1) j ^^ hor A i j) := by
  by_cases hi : (n : ℤ) < i
  · rw [paint_right hi,paint_right (show (n:ℤ) < i+1 by omega),hor_off h (.inl hi)]
    rfl
  unfold paint
  rw [show ((n:ℤ)+1-i).toNat = ((n:ℤ)+1-(i+1)).toNat + 1 by omega,ray]
  rw [show (n:ℤ)+1-1-↑((n:ℤ)+1-(i+1)).toNat = i by omega]

theorem paint_h (h : Touched n A) (i j : ℤ) :
    hor A i j = (paint n A i j ^^ paint n A (i+1) j) := by
  rw [paint_step h i j]
  have aux : ∀ a b : Bool, b = ((a ^^ b) ^^ a) := by decide
  exact aux _ _

theorem paint_v (h : Touched n A) (hc : Closed A) (i j : ℤ) :
    ver A i j = (paint n A i j ^^ paint n A i (j+1)) := by
  generalize hk : ((n:ℤ)+1-i).toNat = k
  induction k generalizing i with
  | zero =>
    have hi : (n:ℤ) < i := by omega
    rw [paint_right hi,paint_right hi,ver_off h (hi.trans_le (le_abs_self _))]
    rfl
  | succ k ih =>
    have hl : ((hor A i j ^^ hor A i (j+1)) ^^ (ver A i j ^^ ver A (i+1) j)) = false := hc (i,j)
    rw [ih (i+1) (by omega)] at hl
    rw [paint_step h i j,paint_step h i (j+1)]
    have aux : ∀ a b c d e : Bool, ((a ^^ b) ^^ (c ^^ (d ^^ e))) = false →
        c = ((d ^^ a) ^^ (e ^^ b)) := by decide
    exact aux _ _ _ _ _ hl
end
end IsingStability.Stopped.Susc.Free.Pei
