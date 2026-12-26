import FiniteWords
import CommonBlock

/-!
# One finite step on the coupled survivors

An injection assigns interior sites to distinct sites of the comparison
torus. Null choices and comparison sites outside the image do nothing
after the common evolution. The probabilities are per site.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Routing
variable {I V Y : Type} (ψ : I ↪ V) (s : Finset ℝ) (z : Y) (f : I → ℝ → Y)

def route (a : Toss V s) : Y :=
  match a.1 with
  | none => z
  | some v => Function.extend ψ f (fun _ _ => z) v (Midpoint.mark s a.2.val)

theorem route_hit (i : I) (x : ↥s) :
    route ψ s z f (some (ψ i),x) = f i (Midpoint.mark s x.val) := by
  simp only [route, ψ.injective.extend_apply]

theorem route_miss (v : V) (hv : v ∉ Set.range ψ) (x : ↥s) :
    route ψ s z f (some v,x) = z := by
  simp only [route, Function.extend_apply' _ _ v hv]

theorem route_cases (a : Toss V s) :
    route ψ s z f a = z ∨ ∃ i, route ψ s z f a = f i (Midpoint.mark s a.2.val) := by
  rcases a with ⟨_|v,x⟩
  · exact Or.inl rfl
  by_cases hv : v ∈ Set.range ψ
  · obtain ⟨i,rfl⟩ := hv
    exact Or.inr ⟨i,route_hit ψ s z f i x⟩
  exact Or.inl (route_miss ψ s z f v hv x)

variable [Fintype I] [Fintype V] [AddCommGroup Y] [Module ℝ Y]

theorem route_average (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (δ : ℝ) :
    (∑ a : Toss V s, tossMass V s δ a • route ψ s z f a) =
      z + δ • ∑ i, ((∑ x ∈ s, Midpoint.mass s x • f i (Midpoint.mark s x)) - z) := by
  let g := Function.extend ψ f (fun _ _ => z)
  refine (toss_average V s hs h1 δ z g).trans ?_
  congr 2
  symm
  apply Fintype.sum_of_injective ψ ψ.injective
  · intro v hv
    simp only [g, Function.extend_apply' _ _ v hv, ← Finset.sum_smul,
      Midpoint.mass_total s hs h1, one_smul, sub_self]
  · intro i
    simp only [g, ψ.injective.extend_apply]

end Routing

section Operator
variable {C S W I V : Type} [Fintype C] [Fintype S] [Fintype W]

abbrev SurvivorOp (C S W : Type) [Fintype C] [Fintype S] [Fintype W] :=
  BVec (Good C S) W →L[ℝ] BVec (Good C S) W

/-- Passing to the joint coordinate norm respects finite weighted sums. -/
def asOperator (C S W : Type) [Fintype C] [Fintype S] [Fintype W] :
    ((Good C S → Block W) →ₗ[ℝ] (Good C S → Block W)) →ₗ[ℝ] SurvivorOp C S W where
  toFun := blockCLM
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (ψ : I ↪ V) (s : Finset ℝ)

def routedGain (a : Toss V s) : (Good C S → Block W) →ₗ[ℝ] (Good C S → Block W) :=
  route ψ s LinearMap.id (fun i u => markedGain (p i) (put i) u) a

theorem routedGain_valid (a : Toss V s) (y : Good C S → Block W) (hy : ∀ i, psd (y i)) :
    (∀ i, psd (routedGain p put ψ s a y i)) ∧
    (∑ i, matrixTrace W (routedGain p put ψ s a y i)).re ≤
      (∑ i, matrixTrace W (y i)).re := by
  unfold routedGain
  rcases route_cases ψ s LinearMap.id
    (fun i u => markedGain (W := W) (p i) (put i) u) a with he|⟨i,he⟩
  · rw [he]
    exact ⟨hy, le_rfl⟩
  · rw [he]
    exact ⟨markedGain_pos _ _ _ hy, markedGain_trace_le _ _ _ hy⟩

variable (D : (S → Block W) →ₗ[ℝ] (S → Block W))

/-- The right factor acts first, even if the site choice is null. -/
def coupledStep (δ : ℝ) (a : Toss V s) : SurvivorOp C S W :=
  blockCLM (routedGain p put ψ s a) * NormedSpace.exp (δ • blockCLM (liftCore (C × C) D))

theorem coupledStep_apply (δ : ℝ) (a : Toss V s) (y : Good C S → Block W) :
    decodeB (coupledStep p put ψ s D δ a (encodeB y)) =
      routedGain p put ψ s a (blockFlow (liftCore (C × C) D) δ y) := rfl

theorem coupledStep_valid [DecidableEq S] (H : EndBlock (S × W)) (hg : IsGKLS H)
    (δ : ℝ) (hδ : 0 ≤ δ) (a : Toss V s) (y : Good C S → Block W) (hy : ∀ i, psd (y i)) :
    let z := decodeB (coupledStep p put ψ s (restrictedGen H) δ a (encodeB y))
    (∀ i, psd (z i)) ∧ (∑ i, matrixTrace W (z i)).re ≤ (∑ i, matrixTrace W (y i)).re := by
  have h := routedGain_valid p put ψ s a _ (commonBlock_pos H hg δ hδ y hy)
  rw [commonBlock_trace H hg δ hδ y] at h
  exact h

variable [Fintype I] [Fintype V]
    (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (hp : ∀ i x, p i x ∈ s)

def refreshOp : SurvivorOp C S W :=
  blockCLM (∑ i, (averagedGain (p i) (put i) - LinearMap.id))

include hs h1 hp in
theorem coupledStep_mean (δ : ℝ) :
    (∑ a, tossMass V s δ a • coupledStep p put ψ s D δ a) =
      (1 + δ • refreshOp p put) * NormedSpace.exp (δ • blockCLM (liftCore (C × C) D)) := by
  have h := route_average ψ s LinearMap.id
    (fun i u => markedGain (W := W) (p i) (put i) u) hs h1 δ
  simp only [fun i => markedGain_average (W := W) (p i) (put i) s hs h1 (hp i)] at h
  have hv := congrArg (asOperator C S W) h
  rw [map_sum, map_add, map_smul] at hv
  simp only [map_smul] at hv
  have hmul := congrArg (· * NormedSpace.exp (δ • blockCLM (liftCore (C × C) D))) hv
  rw [Finset.sum_mul] at hmul
  exact hmul

theorem refresh_add_common :
    refreshOp p put + blockCLM (liftCore (C × C) D) = blockCLM (killedGen p put D) := by
  rw [killedGen_decomposition, add_comm]
  rfl

end Operator
end
end IsingStability.Stopped
