import IsingRates

/-!
# The Ising Hamiltonian and its one-spin energy losses

The sites form an arbitrary finite type. The first part admits real
symmetric coupling weights with zero diagonal and nonuniform fields.
The second part specializes the weights to a loop-free undirected
neighbourhood relation with a constant coupling and a uniform field.
The factor 1/2 compensates for the two orientations of each bond.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A]

def isingBond (J : A → A → ℝ) (x y : Spin A) : ℝ :=
  ∑ i, spinSign (x i) * ∑ j, J i j * spinSign (y j)

def isingEnergy (J : A → A → ℝ) (h : A → ℝ) (x : Spin A) : ℝ :=
  -(isingBond J x x) / 2 - ∑ i, h i * spinSign (x i)

def isingField (J : A → A → ℝ) (h : A → ℝ) (i : A) (x : Spin A) : ℝ :=
  h i + ∑ j, J i j * spinSign (x j)

theorem isingBond_comm (J : A → A → ℝ) (hs : ∀ i j, J i j = J j i) (x y : Spin A) :
    isingBond J x y = isingBond J y x := by
  simp only [isingBond, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

variable [DecidableEq A]

theorem isingBond_update (J : A → A → ℝ) (i : A) (x y : Spin A) (a : Bool) :
    isingBond J (Function.update x i a) y - isingBond J x y =
      (spinSign a - spinSign (x i)) * ∑ j, J i j * spinSign (y j) := by
  unfold isingBond
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self, sub_mul]
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  · simp

theorem isingField_update (J : A → A → ℝ) (h : A → ℝ) (i : A)
    (h0 : J i i = 0) (x : Spin A) (a : Bool) :
    isingField J h i (Function.update x i a) = isingField J h i x := by
  unfold isingField
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp [h0]
  · rw [Function.update_of_ne hj]

/-- The initial energy minus the energy after an arbitrary one-bit write. -/
theorem isingEnergy_update (J : A → A → ℝ) (h : A → ℝ)
    (hs : ∀ i j, J i j = J j i) (i : A) (h0 : J i i = 0) (x : Spin A) (a : Bool) :
    isingEnergy J h x - isingEnergy J h (Function.update x i a) =
      (spinSign a - spinSign (x i)) * isingField J h i x := by
  have hrow := add_left_cancel (isingField_update J h i h0 x a)
  have h₁ := isingBond_update J i x (Function.update x i a) a
  have h₂ := isingBond_update J i x x a
  rw [hrow, isingBond_comm J hs x (Function.update x i a)] at h₁
  have hz : (∑ j, h j * spinSign (Function.update x i a j)) - (∑ j, h j * spinSign (x j)) =
      h i * (spinSign a - spinSign (x i)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [Function.update_self, mul_sub]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · simp
  unfold isingEnergy isingField
  linarith only [h₁, h₂, hz]

theorem isingEnergy_flip (J : A → A → ℝ) (h : A → ℝ)
    (hs : ∀ i j, J i j = J j i) (i : A) (h0 : J i i = 0) (x : Spin A) :
    isingEnergy J h x - isingEnergy J h (Function.update x i (!(x i))) =
      isingLoss (x i) (isingField J h i x) := by
  rw [isingEnergy_update J h hs i h0]
  cases x i <;> norm_num [spinSign, isingLoss]

/-- On the graph each ordered neighbouring pair has weight J. -/
def neighborWeight (N : A → Finset A) (J : ℝ) (i j : A) : ℝ :=
  if j ∈ N i then J else 0

def graphEnergy (N : A → Finset A) (J h : ℝ) (x : Spin A) : ℝ :=
  isingEnergy (neighborWeight N J) (fun _ => h) x

def graphField (N : A → Finset A) (J h : ℝ) (i : A) (x : Spin A) : ℝ :=
  J * (∑ j ∈ N i, spinSign (x j)) + h

theorem isingField_neighbors (N : A → Finset A) (J h : ℝ) (i : A) (x : Spin A) :
    isingField (neighborWeight N J) (fun _ => h) i x = graphField N J h i x := by
  unfold isingField neighborWeight graphField
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [add_comm, show Finset.univ.filter (fun j => j ∈ N i) = N i by ext; simp,
    Finset.mul_sum]

theorem graphEnergy_flip (N : A → Finset A) (J h : ℝ)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (i : A) (h0 : i ∉ N i) (x : Spin A) :
    graphEnergy N J h x - graphEnergy N J h (Function.update x i (!(x i))) =
      isingLoss (x i) (graphField N J h i x) := by
  have hw : ∀ j k, neighborWeight N J j k = neighborWeight N J k j := by
    intro j k
    unfold neighborWeight
    simp only [hs j k]
  unfold graphEnergy
  rw [isingEnergy_flip _ _ hw i (by simp [neighborWeight,h0]), isingField_neighbors]

theorem graphEnergy_flip_rate (N : A → Finset A) (J h β : ℝ)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (i : A) (h0 : i ∉ N i) (x : Spin A) :
    isingRate β (graphEnergy N J h x - graphEnergy N J h (Function.update x i (!(x i)))) =
      if x i then 1 - isingProb β (graphField N J h i x) else isingProb β (graphField N J h i x) := by
  rw [graphEnergy_flip N J h hs i h0, isingRate_loss]

end
noncomputable section

variable {A : Type}

/-- Local order is enough for the backward cone. -/
theorem graphProb_mono (N : A → Finset A) {J β : ℝ} (h : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (i : A) {x y : Spin A} (hxy : ∀ j ∈ N i, x j ≤ y j) :
    isingProb β (graphField N J h i x) ≤ isingProb β (graphField N J h i y) :=
  isingProb_mono hb (add_le_add_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => spinSign_mono (hxy j hj))) hJ) h)

theorem graphField_abs (N : A → Finset A) {J : ℝ} (h : ℝ) (hJ : 0 ≤ J)
    (i : A) (x : Spin A) :
    |graphField N J h i x| ≤ (N i).card * J + |h| := by
  have hs : |∑ j ∈ N i, spinSign (x j)| ≤ ((N i).card : ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have ha (j : A) : |spinSign (x j)| = 1 := by cases x j <;> simp [spinSign]
    simp [ha]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hJ,mul_comm ((N i).card : ℝ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hs hJ) _

/-- The bound in (2.1) on a graph of degree 2d at the current site. -/
theorem graphRate_floor (N : A → Finset A) {J β : ℝ} (h : ℝ) (hJ : 0 ≤ J)
    (hb : 0 ≤ β) (d : ℕ) (i : A) (hd : (N i).card = 2*d) (x : Spin A) :
    (1 + Real.exp (2 * β * (2 * d * J + |h|)))⁻¹ ≤
      isingRate β (isingLoss (x i) (graphField N J h i x)) := by
  have hf := graphField_abs N h hJ i x
  rw [hd] at hf
  push_cast at hf
  have hl : -(2 * (2 * d * J + |h|)) ≤ isingLoss (x i) (graphField N J h i x) := by
    rcases abs_le.mp hf with ⟨hlo,hhi⟩
    unfold isingLoss
    split <;> linarith
  have hc := isingRate_mono hb hl
  unfold isingRate at hc
  rw [show -β * -(2 * (2 * d * J + |h|)) = 2 * β * (2 * d * J + |h|) by ring] at hc
  exact hc

end
end IsingStability.Stopped
