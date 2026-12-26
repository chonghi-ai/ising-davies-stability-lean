import SuscStatic

/-! # A finite collar converts nonsummable lattice correlations to large block tests -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc
open Matrix


variable {d : ℕ}

def point (z : ℤ) {n : ℕ} (x : TorusSite d n) : PhaseSite d :=
  fun i => ((x i).val : ℤ) + z

def grid (d n : ℕ) (z : ℤ) : Finset (PhaseSite d) :=
  Finset.univ.image (point z (d := d) (n := n))

theorem grid_card (d n : ℕ) (z : ℤ) : (grid d n z).card = n^d := by
  have hi : Function.Injective (point z (d := d) (n := n)) := by
    intro x y h
    funext i
    have he := congrFun h i
    unfold point at he
    apply Fin.ext
    omega
  rw [grid,Finset.card_image_of_injective _ hi,Finset.card_univ,torusSite_card]

theorem grid_mem (x : PhaseSite d) (n : ℕ) (z : ℤ) :
    x ∈ grid d n z ↔ ∀ i, z ≤ x i ∧ x i < (n:ℤ) + z := by
  rw [grid,Finset.mem_image]
  constructor
  · rintro ⟨y,_,rfl⟩ i
    unfold point
    omega
  intro hx
  let y : TorusSite d n := fun i => ⟨(x i-z).toNat,by have hs := hx i; omega⟩
  refine ⟨y,Finset.mem_univ _,?_⟩
  funext i
  have hs := hx i
  simp only [point,y]
  omega

theorem grid_cover (s : Finset (PhaseSite d)) :
    ∃ A B : Finset (PhaseSite d), 0 < A.card ∧ B.card = 3^d * A.card ∧
      A ⊆ B ∧ ∀ x ∈ A, ∀ y ∈ s, x + y ∈ B := by
  let h (y : PhaseSite d) := Finset.univ.sup fun i => (y i).natAbs
  let r := s.sup h + 1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨grid d r 0,grid d (3*r) (-(r:ℤ)),?_,?_,?_,?_⟩
  · rw [grid_card]
    exact pow_pos hr d
  · rw [grid_card,grid_card,mul_pow]
  · intro x hx
    rw [grid_mem] at hx ⊢
    intro i
    have hb := hx i
    omega
  intro x hx y hy
  rw [grid_mem] at hx ⊢
  intro i
  have hb := hx i
  have hm : (y i).natAbs < r := Nat.lt_succ_of_le
    ((Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := h) hy))
  rw [Pi.add_apply]
  omega

def pairSum (G : PhaseSite d → ℝ) (B : Finset (PhaseSite d)) :=
  ∑ x ∈ B, ∑ y ∈ B, G (y-x)

theorem pair_lower (G : PhaseSite d → ℝ) (hn : ∀ z, 0 ≤ G z)
    (s A B : Finset (PhaseSite d)) (ha : A ⊆ B)
    (hs : ∀ x ∈ A, ∀ y ∈ s, x + y ∈ B) :
    (A.card : ℝ) * (∑ z ∈ s, G z) ≤ pairSum G B := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ha
      (f := fun x => ∑ y ∈ B, G (y-x)) (fun _ _ _ => Finset.sum_nonneg fun _ _ => hn _))
  refine Finset.sum_le_sum fun x hx => ?_
  have ht : s.image (fun y => x+y) ⊆ B := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact hs x hx z hz
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ht
    (f := fun y => G (y-x)) (fun _ _ _ => hn _))
  rw [Finset.sum_image (fun _ _ _ _ he => add_left_cancel he)]
  simp

end Susc
end
end IsingStability.Stopped

