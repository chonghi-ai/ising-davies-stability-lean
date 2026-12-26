import MarkCountUnion

/-! # Refining a finite family of overlapping time intervals into disjoint slices -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}

theorem mark_empty (y : TrueWord d R s) : markedCount (fun _ => ∅) y = 0 := by
  induction y with
  | nil => simp [markedCount]
  | cons p l ih =>
    simp [markedCount] at ih ⊢

theorem mark_add (E : ClockCube d R → Set Mark) (x y : TrueWord d R s) :
    markedCount E (x ++ y) = markedCount E x + markedCount E y := by
  simp [markedCount]

theorem markGrid [Fintype K] (a b : K → Span) (hab : ∀ k, a k ≤ b k) :
    ∃ (N : ℕ) (u : ℕ → Span) (p q : K → ℕ), Monotone u ∧
      (∀ i j, i < j → j < N → u i < u j) ∧
      (∀ k, p k ≤ q k) ∧ (∀ k, q k < N) ∧ (∀ k, u (p k) = a k) ∧ (∀ k, u (q k) = b k) := by
  classical
  let z : Span := ⟨0,le_rfl⟩
  let s := insert z (Finset.univ.image a ∪ Finset.univ.image b)
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨z,Finset.mem_insert_self _ _⟩
  let e := s.orderIsoOfFin rfl
  let v (i : ℕ) : Fin s.card := ⟨min i (s.card-1),by omega⟩
  let u (i : ℕ) := (e (v i)).val
  let p (k : K) := e.symm ⟨a k,by simp [s]⟩
  let q (k : K) := e.symm ⟨b k,by simp [s]⟩
  have hv (i : Fin s.card) : v i = i := Fin.ext (min_eq_left (by omega))
  refine ⟨s.card,u,fun k => (p k).val,fun k => (q k).val,?_,?_,?_,fun k => (q k).isLt,?_,?_⟩
  · intro i j hij
    exact e.monotone (show v i ≤ v j from min_le_min_right _ hij)
  · intro i j hij hj
    exact e.strictMono (show v i < v j from show min i (s.card-1) < min j (s.card-1) by omega)
  · intro k
    exact e.symm.monotone (show (⟨a k,by simp [s]⟩ : ↥s) ≤ ⟨b k,by simp [s]⟩ from hab k)
  · intro k
    simp only [u,hv,p,e.apply_symm_apply]
  · intro k
    simp only [u,hv,q,e.apply_symm_apply]

theorem grid_separated (u : ℕ → Span) (hu : Monotone u) (N : ℕ) :
    Separated (fun i : Fin N => u i) (fun i => u (i.val+1)) Finset.univ := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact not_lt_of_ge (hi.2.trans (hu h)) hj.1
  · exact not_lt_of_ge (hj.2.trans (hu h)) hi.1

def slab (p q i : ℕ) (E : ClockCube d R → Set Mark) :=
  if p ≤ i ∧ i < q then E else fun _ => ∅

theorem grid_total {M : Type} [AddCommMonoid M] {p q N : ℕ} (hq : q ≤ N) (f : ℕ → M) :
    (∑ i : Fin N, if p ≤ i.val ∧ i.val < q then f i else 0) =
    ∑ i ∈ Finset.Ico p q, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if p ≤ i ∧ i < q then f i else 0),← Finset.sum_filter]
  have eq : ((Finset.range N).filter fun i => p ≤ i ∧ i < q) = Finset.Ico p q := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [eq]

theorem grid_area (u : ℕ → Span) {p q N : ℕ} (hp : p ≤ q) (hq : q ≤ N)
    (E : ClockCube d R → Set Mark) :
    (∑ i : Fin N, ((u (i.val+1)).val-(u i).val) * markArea (slab p q i E)) =
    ((u q).val-(u p).val) * markArea E := by
  have he (i : Fin N) :
      ((u (i.val+1)).val-(u i).val) * markArea (slab p q i E) =
      if p ≤ i.val ∧ i.val < q then ((u (i.val+1)).val-(u i).val) * markArea E else 0 := by
    unfold slab
    split <;> simp [markArea]
  simp_rw [he]
  rw [grid_total hq (fun i => ((u (i+1)).val-(u i).val) * markArea E),
    ← Finset.sum_mul,Finset.sum_Ico_sub (fun i => (u i).val) hp]

namespace Schedule
variable (S : Schedule d J h β)

theorem grid_count (u : ℕ → Span) (hu : Monotone u) {p q N : ℕ} (hp : p ≤ q) (hq : q ≤ N)
    (E : ClockCube d R → Set Mark) (ω : Space d) :
    (∑ i : Fin N, markedCount (slab p q i E) (S.markedRings R (u i) (u (i.val+1)) ω)) =
    markedCount E (S.markedRings R (u p) (u q) ω) := by
  let f (i : ℕ) := markedCount E (S.markedRings R (u i) (u (i+1)) ω)
  have he (i : Fin N) : markedCount (slab p q i E) (S.markedRings R (u i) (u (i.val+1)) ω) =
      if p ≤ i.val ∧ i.val < q then f i else 0 := by
    unfold slab
    split <;> simp [f,mark_empty]
  simp_rw [he]
  rw [grid_total hq f]
  clear hq he
  induction q, hp using Nat.le_induction with
  | base => simp [markedRings,rawRings_refl,markedCount]
  | succ q h ih =>
    rw [Finset.sum_Ico_succ_top h,ih]
    dsimp only [f,markedRings]
    rw [← mark_add,rawRings_glue _ _ _ (hu h) (hu (Nat.le_succ _))]

end Schedule

end ClockGrid
end
end IsingStability.Stopped

