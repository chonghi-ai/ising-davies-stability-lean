import MarkKernel

/-!
# Finite block transport and the coupled resampling kernel

Labels are finite. The carried block lies in an arbitrary real module V.
All maps on block arrays are linear, even on signed or non-Hermitian inputs.
The cone is only used for positivity of the gain terms.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open IsingStability.Pilot
open scoped Classical
noncomputable section

variable {I J X V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A single block at one classical label. -/
def atom (i : I) : V →ₗ[ℝ] (I → V) where
  toFun v j := if i = j then v else 0
  map_add' u v := by funext j; by_cases h : i = j <;> simp [h]
  map_smul' r u := by funext j; by_cases h : i = j <;> simp [h]

theorem atom_apply (i : I) (v : V) (j : I) : atom i v j = if i = j then v else 0 := rfl

theorem sum_atom [Fintype I] (y : I → V) : ∑ i, atom i (y i) = y := by
  funext j
  simp [Finset.sum_apply, atom_apply]

/-- Extend a family of block columns to an operator. -/
def columns [Fintype I] (f : I → V →ₗ[ℝ] W) : (I → V) →ₗ[ℝ] W where
  toFun y := ∑ i, f i (y i)
  map_add' u v := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r u := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem columns_atom [Fintype I] (f : I → V →ₗ[ℝ] W) (i : I) (v : V) :
    columns f (atom i v) = f i v := by
  change ∑ j, f j (atom i v j) = _
  simp [atom_apply, apply_ite]

def atInput (v : V) : (V →ₗ[ℝ] W) →ₗ[ℝ] W where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sum_at (s : Finset I) (f : I → V →ₗ[ℝ] W) (v : V) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := map_sum (atInput v) f s

/-- Push a block array along any label map, adding all collisions. -/
def push [Fintype I] (f : I → J) : (I → V) →ₗ[ℝ] (J → V) :=
  columns (fun i => atom (f i))

theorem push_atom [Fintype I] (f : I → J) (i : I) (v : V) :
    push f (atom i v) = atom (f i) v :=
  columns_atom _ _ _

theorem push_apply [Fintype I] (f : I → J) (x : I → V) (j : J) :
    push f x j = ∑ i, if f i = j then x i else 0 :=
  Finset.sum_apply j _ (fun i => atom (f i) (x i))

def total (I : Type) [Fintype I] (tr : V →ₗ[ℝ] W) : (I → V) →ₗ[ℝ] W :=
  columns (fun _ => tr)

theorem total_apply [Fintype I] (tr : V →ₗ[ℝ] W) (y : I → V) :
    total I tr y = ∑ i, tr (y i) := rfl

theorem total_atom [Fintype I] (tr : V →ₗ[ℝ] W) (i : I) (v : V) :
    total I tr (atom i v) = tr v := columns_atom _ _ _

theorem total_push [Fintype I] [Fintype J] (tr : V →ₗ[ℝ] W) (f : I → J) (y : I → V) :
    total J tr (push f y) = total I tr y := by
  rw [← sum_atom y]
  simp only [map_sum, push_atom, total_atom]

variable [Fintype X]

/-- The gain in the one-copy heat-bath update. -/
def gain (p : X → ℝ) (put : X → Bool → X) : (X → V) →ₗ[ℝ] (X → V) :=
  columns fun x => weigh (p x) (fun a => atom (put x a))

/-- One shared mark, two thresholds and just one carried exterior block. -/
def pairGain (p : X → ℝ) (put : X → Bool → X) :
    (X × X → V) →ₗ[ℝ] (X × X → V) :=
  columns fun x => weighPair (p x.1) (p x.2) (fun a b => atom (put x.1 a, put x.2 b))

theorem gain_atom (p : X → ℝ) (put : X → Bool → X) (x : X) (v : V) :
    gain p put (atom x v) = weigh (p x) (fun a => atom (put x a) v) := by
  rw [gain, columns_atom]
  exact weigh_map (atInput (W := X → V) v) (p x) (fun a => atom (put x a))

theorem pairGain_atom (p : X → ℝ) (put : X → Bool → X) (x : X × X) (v : V) :
    pairGain p put (atom x v) =
      weighPair (p x.1) (p x.2) (fun a b => atom (put x.1 a, put x.2 b) v) := by
  rw [pairGain, columns_atom]
  exact weighPair_map (atInput (W := X × X → V) v) (p x.1) (p x.2) (fun a b => atom (put x.1 a, put x.2 b))

theorem pairGain_left (p : X → ℝ) (put : X → Bool → X) (y : X × X → V) :
    push Prod.fst (pairGain p put y) = gain p put (push Prod.fst y) := by
  rw [← sum_atom y]
  simp only [map_sum, pairGain_atom, push_atom, gain_atom, weighPair_map, weighPair_fst]

theorem pairGain_right (p : X → ℝ) (put : X → Bool → X) (y : X × X → V) :
    push Prod.snd (pairGain p put y) = gain p put (push Prod.snd y) := by
  rw [← sum_atom y]
  simp only [map_sum, pairGain_atom, push_atom, gain_atom, weighPair_map, weighPair_snd]

theorem total_pairGain (tr : V →ₗ[ℝ] W) (p : X → ℝ) (put : X → Bool → X) (y : X × X → V) :
    total _ tr (pairGain p put y) = total _ tr y := by
  rw [← sum_atom y]
  simp only [map_sum, pairGain_atom, weighPair_map, total_atom, weighPair_fst, weigh_const]

/-- The only closure rules used for a positive block. -/
structure ConeLaws (P : V → Prop) : Prop where
  zero : P 0
  add : ∀ {u v}, P u → P v → P (u + v)
  smul : ∀ {r : ℝ} {v}, 0 ≤ r → P v → P (r • v)

variable {P : V → Prop}

theorem cone_sum (h : ConeLaws P) (s : Finset I) (f : I → V) (hf : ∀ i, P (f i)) :
    P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact h.add (hf i) ih

theorem atom_pos (h : ConeLaws P) {v : V} (hv : P v) (i j : I) : P (atom i v j) := by
  rw [atom_apply]
  split
  · exact hv
  · exact h.zero

theorem push_pos [Fintype I] (h : ConeLaws P) (f : I → J) {y : I → V}
    (hy : ∀ i, P (y i)) (j : J) : P (push f y j) := by
  rw [push_apply]
  exact cone_sum h _ _ (fun i => atom_pos h (hy i) (f i) j)

theorem pairGain_pos (h : ConeLaws P) (p : X → ℝ) (hp : ∀ x, p x ∈ Set.Icc 0 1)
    (put : X → Bool → X) {y : X × X → V} (hy : ∀ i, P (y i)) (j : X × X) :
    P (pairGain p put y j) := by
  rw [← sum_atom y, map_sum, Finset.sum_apply]
  apply cone_sum h
  intro i
  simp only [pairGain_atom, weighPair, Finset.sum_apply, Pi.smul_apply]
  apply cone_sum h
  intro a
  apply cone_sum h
  intro b
  exact h.smul (markWeight_nonneg (hp i.1) (hp i.2) a b) (atom_pos h (hy i) _ _)

end
end IsingStability.Stopped
