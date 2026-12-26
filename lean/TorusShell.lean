import ShellGraph

/-!
# The periodic nearest-neighbour graph in arbitrary dimension

A point has d coordinates in the half-open range from 0 to L.
In one coordinate the edge across the seam has ordinary gap L-1.
Depth is the sum of the shorter cyclic distances from the centre.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Classical

abbrev TorusSite (d L : ℕ) := Fin d → Fin L

variable {d L : ℕ}

def coordGap (x y : Fin L) : ℕ := (x.val - y.val) + (y.val - x.val)

def coordDist (x y : Fin L) : ℕ := min (coordGap x y) (L - coordGap x y)

def coordEdge (x y : Fin L) : Prop := coordGap x y = 1 ∨ coordGap x y = L - 1

theorem coordGap_comm (x y : Fin L) : coordGap x y = coordGap y x :=
  Nat.add_comm _ _

theorem coordEdge_step (o x y : Fin L) (h : coordEdge x y) :
    coordDist o y ≤ coordDist o x + 1 := by
  unfold coordEdge coordGap at h
  unfold coordDist coordGap
  omega

def torusDepth (o x : TorusSite d L) : ℕ := ∑ j, coordDist (o j) (x j)

def torusAdj (x y : TorusSite d L) : Prop :=
  ∃ i, coordEdge (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

def torusNbr (x : TorusSite d L) : Finset (TorusSite d L) :=
  Finset.univ.filter (torusAdj x)

theorem mem_torusNbr (x y : TorusSite d L) : y ∈ torusNbr x ↔ torusAdj x y := by
  simp [torusNbr]

theorem torusNbr_symm (x y : TorusSite d L) : y ∈ torusNbr x ↔ x ∈ torusNbr y := by
  rw [mem_torusNbr,mem_torusNbr]
  have hs (a b : TorusSite d L) (h : torusAdj a b) : torusAdj b a := by
    obtain ⟨i,h₁,h₂⟩ := h
    refine ⟨i, ?_, fun j hj => (h₂ j hj).symm⟩
    rwa [coordEdge,coordGap_comm]
  exact ⟨hs x y, hs y x⟩

theorem torusNbr_loopless (hL : 3 ≤ L) (x : TorusSite d L) : x ∉ torusNbr x := by
  rw [mem_torusNbr]
  rintro ⟨i,h,_⟩
  unfold coordEdge coordGap at h
  omega

/-- Cancellation of the unchanged coordinates isolates the single relevant distance. -/
theorem torusDepth_cancel (o x y : TorusSite d L) (i : Fin d)
    (h : ∀ j, j ≠ i → x j = y j) :
    torusDepth o y + coordDist (o i) (x i) = torusDepth o x + coordDist (o i) (y i) := by
  have he : (∑ j ∈ Finset.univ.erase i, coordDist (o j) (x j)) =
      ∑ j ∈ Finset.univ.erase i, coordDist (o j) (y j) :=
    Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.mem_erase.mp hj).1])
  unfold torusDepth
  rw [← Finset.sum_erase_add _ (fun j => coordDist (o j) (x j)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => coordDist (o j) (y j)) (Finset.mem_univ i), he]
  omega

theorem torusDepth_step (o x y : TorusSite d L) (h : y ∈ torusNbr x) :
    torusDepth o y ≤ torusDepth o x + 1 := by
  obtain ⟨i,h₁,h₂⟩ := (mem_torusNbr x y).mp h
  have he := torusDepth_cancel o x y i h₂
  have hs := coordEdge_step (o i) (x i) (y i) h₁
  omega

/-- Both shared layers are taken at the given centre j. No chart-size
condition is required for this split, including when the ball wraps. -/
def torusShell (d L : ℕ) (hL : 3 ≤ L) (j : Fin d → Fin L) (R : ℕ) :
    ShellGraph (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
      (ExteriorAt (torusDepth j) R) :=
  ShellGraph.ofDepth (torusDepth j) R torusNbr torusNbr_symm (torusNbr_loopless hL)
    (torusDepth_step j)

/-- The two cyclic directions, with wrap-around at both endpoints. -/
def coordMove (x : Fin L) (b : Bool) : Fin L :=
  if b then
    if h : x.val + 1 < L then ⟨x.val + 1,h⟩ else ⟨0,by omega⟩
  else
    if x.val = 0 then ⟨L - 1,by have h := x.isLt; omega⟩ else ⟨x.val - 1,by omega⟩

theorem coordEdge_iff (hL : 3 ≤ L) (x y : Fin L) :
    coordEdge x y ↔ y = coordMove x true ∨ y = coordMove x false := by
  simp only [coordEdge, coordGap, coordMove, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff]
  split_ifs <;> simp only <;> omega

theorem coordMove_edge (hL : 3 ≤ L) (x : Fin L) (b : Bool) :
    coordEdge x (coordMove x b) := by
  rw [coordEdge_iff hL]
  cases b <;> simp

theorem coordMove_inj (hL : 3 ≤ L) (x : Fin L) : Function.Injective (coordMove x) := by
  intro a b h
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [coordMove, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at h
    split_ifs at h <;> simp only at h <;> omega

def torusMove (x : TorusSite d L) (k : Fin d × Bool) : TorusSite d L :=
  Function.update x k.1 (coordMove (x k.1) k.2)

theorem torusMove_inj (hL : 3 ≤ L) (x : TorusSite d L) : Function.Injective (torusMove x) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hi := congrFun h i
  simp only [torusMove,Function.update_self] at hi
  by_cases hij : i = j
  · subst j
    rw [Function.update_self] at hi
    exact congrArg (Prod.mk i) (coordMove_inj hL _ hi)
  rw [Function.update_of_ne hij] at hi
  have he := coordMove_edge hL (x i) a
  rw [hi] at he
  unfold coordEdge coordGap at he
  omega

theorem torusNbr_image (hL : 3 ≤ L) (x : TorusSite d L) :
    torusNbr x = Finset.univ.image (torusMove x) := by
  ext y
  rw [mem_torusNbr,Finset.mem_image]
  constructor
  · rintro ⟨i,h₁,h₂⟩
    have hb : ∃ b, y i = coordMove (x i) b := by
      rcases (coordEdge_iff hL _ _).mp h₁ with h | h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    obtain ⟨b,hb⟩ := hb
    refine ⟨(i,b),Finset.mem_univ _,?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp [torusMove,hb]
    · exact (Function.update_of_ne h _ _).trans (h₂ j h)
  · rintro ⟨⟨i,b⟩,_,rfl⟩
    refine ⟨i,?_,fun j h => (Function.update_of_ne h _ _).symm⟩
    simp only [torusMove, Function.update_self]
    exact coordMove_edge hL _ _

theorem torusNbr_card (hL : 3 ≤ L) (x : TorusSite d L) :
    (torusNbr x).card = 2 * d := by
  rw [torusNbr_image hL,Finset.card_image_of_injective _ (torusMove_inj hL x)]
  simp [Nat.mul_comm]

/-- One step along a shortest coordinate arc always decreases distance. -/
theorem coordDist_down (o x : Fin L) (hne : x ≠ o) :
    ∃ b, coordDist o (coordMove x b) + 1 = coordDist o x := by
  have h : coordDist o (coordMove x true) + 1 = coordDist o x ∨
      coordDist o (coordMove x false) + 1 = coordDist o x := by
    simp only [coordMove,Bool.false_eq_true,↓reduceIte,coordDist,coordGap]
    split_ifs <;> simp only <;> omega
  exact h.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

theorem torusDepth_self (o : TorusSite d L) : torusDepth o o = 0 := by
  simp [torusDepth,coordDist,coordGap]

theorem torusDepth_down (hL : 3 ≤ L) (o x : TorusSite d L) (hne : x ≠ o) :
    ∃ y ∈ torusNbr x, torusDepth o y + 1 = torusDepth o x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨b,hb⟩ := coordDist_down (o i) (x i) hi
  let y := torusMove x (i,b)
  have he : ∀ j, j ≠ i → x j = y j := fun j hj => (Function.update_of_ne hj _ _).symm
  have h := torusDepth_cancel o x y i he
  have hy : y i = coordMove (x i) b := Function.update_self _ _ _
  rw [hy] at h
  refine ⟨y,?_,by omega⟩
  rw [torusNbr_image hL]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (i,b))

/-- A walk starts at o and adds one edge at a time. Repeated sites are allowed. -/
inductive TorusWalk (o : TorusSite d L) : TorusSite d L → ℕ → Prop where
  | nil : TorusWalk o o 0
  | step {x y : TorusSite d L} {n : ℕ} :
      TorusWalk o x n → y ∈ torusNbr x → TorusWalk o y (n + 1)

theorem torusDepth_le_walk {o x : TorusSite d L} {n : ℕ} (hw : TorusWalk o x n) :
    torusDepth o x ≤ n := by
  induction hw with
  | nil => exact (torusDepth_self o).le
  | step _ h ih => exact (torusDepth_step _ _ _ h).trans (Nat.succ_le_succ ih)

theorem torusDepth_walk (hL : 3 ≤ L) (o x : TorusSite d L) :
    TorusWalk o x (torusDepth o x) := by
  generalize he : torusDepth o x = n
  induction n generalizing x with
  | zero =>
    by_cases hx : x = o
    · subst x
      exact .nil
    obtain ⟨y,_,hy⟩ := torusDepth_down hL o x hx
    omega
  | succ n ih =>
    have hx : x ≠ o := by
      rintro rfl
      rw [torusDepth_self] at he
      omega
    obtain ⟨y,hxy,hy⟩ := torusDepth_down hL o x hx
    exact .step (ih y (by omega)) ((torusNbr_symm x y).mp hxy)

/-- The explicit cyclic sum is exactly the graph metric. -/
theorem torusDepth_shortest (hL : 3 ≤ L) (o x : TorusSite d L) :
    IsLeast {n : ℕ | TorusWalk o x n} (torusDepth o x) :=
  ⟨torusDepth_walk hL o x, fun _ hw => torusDepth_le_walk hw⟩

end
end IsingStability.Stopped
