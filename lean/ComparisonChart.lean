import TorusShell

/-!
# From the original torus to the finite comparison torus

Choose the shortest signed displacement from the given centre, breaking
ties in the positive direction. Reduction modulo the comparison side is
injective throughout the ball of radius R+1. It transports the full
neighbourhood of every site at depth at most R.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem torusSite_card (d b : ℕ) : Fintype.card (TorusSite d b) = b ^ d := by
  simp [TorusSite]

variable {d L b R : ℕ}

/-- The representative of x-j in (-L/2, L/2]. -/
def signedCoord (j x : Fin L) : ℤ :=
  let t := (x.val : ℤ) - j.val
  if (L : ℤ) < 2*t then t - L else if 2*t ≤ -(L : ℤ) then t + L else t

theorem signedCoord_window (j x : Fin L) :
    -(L : ℤ) < 2 * signedCoord j x ∧ 2 * signedCoord j x ≤ (L : ℤ) := by
  unfold signedCoord
  dsimp only
  split_ifs <;> omega

theorem signedCoord_mod (j x : Fin L) :
    signedCoord j x % (L : ℤ) = ((x.val : ℤ) - j.val) % (L : ℤ) := by
  unfold signedCoord
  dsimp only
  split_ifs
  · exact Int.sub_emod_right _ _
  · exact Int.add_emod_right _ _
  · rfl

theorem signedCoord_abs (j x : Fin L) :
    (signedCoord j x).natAbs = coordDist j x := by
  rw [Int.natAbs_eq_iff]
  unfold signedCoord coordDist coordGap
  dsimp only
  split_ifs <;> omega

theorem signedCoord_injective (j : Fin L) : Function.Injective (signedCoord j) := by
  intro x y h
  apply Fin.ext
  unfold signedCoord at h
  dsimp only at h
  split_ifs at h <;> omega

theorem signedCoord_bound (j x : TorusSite d L) (hx : torusDepth j x ≤ R) (k : Fin d) :
    -(R : ℤ) ≤ signedCoord (j k) (x k) ∧ signedCoord (j k) (x k) ≤ (R : ℤ) := by
  have ha : coordDist (j k) (x k) ≤ torusDepth j x :=
    Finset.single_le_sum (f := fun i => coordDist (j i) (x i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have h := signedCoord_abs (j k) (x k)
  omega

theorem torusDepth_signed (j x : TorusSite d L) :
    torusDepth j x = ∑ k, (signedCoord (j k) (x k)).natAbs := by
  simp only [torusDepth, signedCoord_abs]

def reduceCoord (hb : 0 < b) (z : ℤ) : Fin b :=
  ⟨(z % (b : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos z (show (0 : ℤ) < b by omega)
    omega⟩

theorem reduceCoord_val (hb : 0 < b) (z : ℤ)
    (hz : -(b : ℤ) < z ∧ z < (b : ℤ)) :
    ((reduceCoord hb z).val : ℤ) = if 0 ≤ z then z else z + b := by
  unfold reduceCoord
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega : (b : ℤ) ≠ 0))]
  split
  · exact Int.emod_eq_of_lt (by omega) hz.2
  · rw [← Int.add_emod_right z (b : ℤ)]
    exact Int.emod_eq_of_lt (by omega) (by omega)

def comparisonSite (hb : 0 < b) (j x : TorusSite d L) : TorusSite d b :=
  fun k => reduceCoord hb (signedCoord (j k) (x k))

theorem comparisonSite_injOn (j : TorusSite d L) (hb : 2*R+3 ≤ b) :
    Set.InjOn (comparisonSite (b := b) (by omega) j) {x | torusDepth j x ≤ R+1} := by
  intro x hx y hy h
  funext k
  apply signedCoord_injective (j k)
  have hx' := signedCoord_bound j x (show torusDepth j x ≤ R+1 from hx) k
  have hy' := signedCoord_bound j y (show torusDepth j y ≤ R+1 from hy) k
  have he := congrArg (fun i : Fin b => (i.val : ℤ)) (congrFun h k)
  simp only [comparisonSite] at he
  rw [reduceCoord_val _ _ (by omega), reduceCoord_val _ _ (by omega)] at he
  split_ifs at he <;> omega

/-- Injection used to interpret the selected comparison site in a branch. -/
def comparisonEmbedding (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (_hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) :
    Inner (torusShell d L hL j R) ↪ TorusSite d b where
  toFun i := comparisonSite (by omega) j (depthChart (torusDepth j) R (.inl i.val))
  inj' := by
    intro x y h
    have hxy (i : Inner (torusShell d L hL j R)) :
        torusDepth j (depthChart (torusDepth j) R (.inl i.val)) ≤ R+1 := by
      have hδ : torusDepth j (depthChart (torusDepth j) R (.inl i.val)) < R := i.property
      omega
    exact Subtype.ext (Sum.inl.inj ((depthChart (torusDepth j) R).injective
      (comparisonSite_injOn j hb (hxy x) (hxy y) h)))

theorem signedCoord_edge (j x y : Fin L) (hl : 2*R+3 ≤ L)
    (hx : -(R : ℤ) ≤ signedCoord j x ∧ signedCoord j x ≤ (R : ℤ))
    (hy : -((R+1 : ℕ) : ℤ) ≤ signedCoord j y ∧ signedCoord j y ≤ ((R+1 : ℕ) : ℤ))
    (he : coordEdge x y) :
    signedCoord j y = signedCoord j x + 1 ∨ signedCoord j y = signedCoord j x - 1 := by
  have hs (v : Fin L) : signedCoord j v = (v.val : ℤ) - j.val - L ∨
      signedCoord j v = (v.val : ℤ) - j.val + L ∨
      signedCoord j v = (v.val : ℤ) - j.val := by
    unfold signedCoord
    dsimp only
    split_ifs <;> simp
  have h₁ := hs x
  have h₂ := hs y
  unfold coordEdge coordGap at he
  omega

theorem reduceCoord_edge (hb : 0 < b) (x y : ℤ)
    (hx : -(b : ℤ) < x ∧ x < (b : ℤ)) (hy : -(b : ℤ) < y ∧ y < (b : ℤ))
    (h : y = x + 1 ∨ y = x - 1) :
    coordEdge (reduceCoord hb x) (reduceCoord hb y) := by
  have h₁ := reduceCoord_val hb x hx
  have h₂ := reduceCoord_val hb y hy
  unfold coordEdge coordGap
  split_ifs at h₁ h₂ <;> omega

theorem comparisonSite_step (j x y : TorusSite d L)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (hx : torusDepth j x ≤ R)
    (he : y ∈ torusNbr x) :
    comparisonSite (b := b) (by omega) j y ∈
      torusNbr (comparisonSite (b := b) (by omega) j x) := by
  have hy := (torusDepth_step j x y he).trans (Nat.succ_le_succ hx)
  obtain ⟨k,hk,hrest⟩ := (mem_torusNbr x y).mp he
  apply (mem_torusNbr _ _).mpr
  refine ⟨k, ?_, fun i hi => by simp only [comparisonSite,hrest i hi]⟩
  have hx' := signedCoord_bound j x hx k
  have hy' := signedCoord_bound j y hy k
  exact reduceCoord_edge _ _ _ (by omega) (by omega) (signedCoord_edge _ _ _ hl hx' hy' hk)

theorem comparisonSite_injOn_nbr (j x : TorusSite d L)
    (hb : 2*R+3 ≤ b) (hx : torusDepth j x ≤ R) :
    Set.InjOn (comparisonSite (b := b) (by omega) j) ↑(torusNbr x) := by
  apply (comparisonSite_injOn j hb).mono
  intro y hy
  exact (torusDepth_step j x y hy).trans (Nat.succ_le_succ hx)

/-- The chart is a bijection of neighbourhoods, including at the boundary. -/
theorem comparisonSite_nbr (j x : TorusSite d L)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (hx : torusDepth j x ≤ R) :
    (torusNbr x).image (comparisonSite (b := b) (by omega) j) =
      torusNbr (comparisonSite (b := b) (by omega) j x) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact comparisonSite_step j x z hl hb hx hz
  · rw [Finset.card_image_iff.mpr (comparisonSite_injOn_nbr j x hb hx),
      torusNbr_card (by omega : 3 ≤ b), torusNbr_card (by omega : 3 ≤ L)]

end
end IsingStability.Stopped
