import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Common evolution on the coupled subspace

Algebraic part of Section 4, Lemmas 4.3(b) and 4.4(a,b). A good label consists
of two cores and one shared boundary label. A block in V records the exterior.
The linear map on S → V can mix both the shared labels and their blocks.
Its physical realization as a restricted Lindblad generator is a separate step.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- Apply the same evolution to each core fibre, keeping its core index fixed. -/
def liftCore (C : Type) {S V : Type} [AddCommGroup V] [Module ℝ V]
    (D : (S → V) →ₗ[ℝ] (S → V)) : (C × S → V) →ₗ[ℝ] (C × S → V) where
  toFun y z := D (fun s => y (z.1, s)) z.2
  map_add' x y := by
    funext z
    exact congrFun (map_add D (fun s => x (z.1, s)) (fun s => y (z.1, s))) z.2
  map_smul' r x := by
    funext z
    exact congrFun (map_smul D r (fun s => x (z.1, s))) z.2

/-- The first marginal on good labels sums over the second core only. -/
def goodLeft (C S V : Type) [Fintype C] [AddCommGroup V] [Module ℝ V] :
    ((C × C) × S → V) →ₗ[ℝ] (C × S → V) where
  toFun y z := ∑ b, y ((z.1, b), z.2)
  map_add' x y := by
    funext z
    exact Finset.sum_add_distrib (f := fun b => x ((z.1, b), z.2))
      (g := fun b => y ((z.1, b), z.2))
  map_smul' r x := by
    funext z
    exact (Finset.smul_sum (r := r) (f := fun b => x ((z.1, b), z.2))).symm

/-- The second marginal on good labels sums over the first core only. -/
def goodRight (C S V : Type) [Fintype C] [AddCommGroup V] [Module ℝ V] :
    ((C × C) × S → V) →ₗ[ℝ] (C × S → V) where
  toFun y z := ∑ a, y ((a, z.1), z.2)
  map_add' x y := by
    funext z
    exact Finset.sum_add_distrib (f := fun a => x ((a, z.1), z.2))
      (g := fun a => y ((a, z.1), z.2))
  map_smul' r x := by
    funext z
    exact (Finset.smul_sum (r := r) (f := fun a => x ((a, z.1), z.2))).symm

variable {C S V : Type} [Fintype C] [AddCommGroup V] [Module ℝ V]

/-- Exchange a finite sum over cores with an arbitrary linear map on shared blocks. -/
private theorem sum_core_apply (D : (S → V) →ₗ[ℝ] (S → V)) (x : C → S → V) (s : S) :
    (∑ c, D (x c) s) = D (fun t => ∑ c, x c t) s := by
  have hx : (fun t => ∑ c, x c t) = ∑ c, x c := by
    funext t
    exact (Finset.sum_apply t Finset.univ x).symm
  rw [hx, map_sum, Finset.sum_apply]

theorem goodLeft_lift (D : (S → V) →ₗ[ℝ] (S → V)) (y : (C × C) × S → V) :
    goodLeft C S V (liftCore (C × C) D y) = liftCore C D (goodLeft C S V y) := by
  funext z
  exact sum_core_apply D (fun b s => y ((z.1, b), s)) z.2

theorem goodRight_lift (D : (S → V) →ₗ[ℝ] (S → V)) (y : (C × C) × S → V) :
    goodRight C S V (liftCore (C × C) D y) = liftCore C D (goodRight C S V y) := by
  funext z
  exact sum_core_apply D (fun a s => y ((a, z.1), s)) z.2

/-- Zero trace production on shared blocks implies zero total trace production.
Use C × C in place of C for the coupled generator. -/
theorem liftCore_total [Fintype S] {T : Type} [AddCommGroup T] [Module ℝ T]
    (D : (S → V) →ₗ[ℝ] (S → V)) (tr : V →ₗ[ℝ] T)
    (h : ∀ z, ∑ s, tr (D z s) = 0) (x : C × S → V) :
    ∑ i, tr (liftCore C D x i) = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun c _ => h (fun s => x (c, s))

/-- A rate-one flip of the shared bit, with gain from the opposite label. -/
def flipShared (V : Type) [AddCommGroup V] [Module ℝ V] :
    (Bool → V) →ₗ[ℝ] (Bool → V) where
  toFun z s := z (!s) - z s
  map_add' x y := by
    funext s
    exact (sub_add_sub_comm (x (!s)) (x s) (y (!s)) (y s)).symm
  map_smul' r x := by
    funext s
    exact (smul_sub r (x (!s)) (x s)).symm

theorem flipShared_total {T : Type} [AddCommGroup T] [Module ℝ T]
    (tr : V →ₗ[ℝ] T) (z : Bool → V) :
    ∑ s, tr (flipShared V z s) = 0 := by
  rw [Fintype.sum_bool, ← map_add]
  change tr (z false - z true + (z true - z false)) = 0
  rw [sub_add_sub_cancel, sub_self, map_zero]

/-- Starting at one coupled label, the generator moves mass between shared
bits and has no output on any other core pair. -/
theorem flipShared_on_atom (u : Bool × Bool) (i : (Bool × Bool) × Bool) :
    liftCore (Bool × Bool) (flipShared ℝ)
      (fun j => if j = (u, false) then (1 : ℝ) else 0) i =
      (if i = (u, true) then (1 : ℝ) else 0) -
      (if i = (u, false) then (1 : ℝ) else 0) := by
  rcases i with ⟨c, s⟩
  cases s <;> simp [liftCore, flipShared]

end
end IsingStability.Stopped
