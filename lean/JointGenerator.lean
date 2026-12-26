import PairKernel
import CommonLift

/-!
# The stopped generator before the first disagreement on S

A good pair consists of two core labels and ONE shared label. The image of K
is an array on all pairs. G and J are restrictions of that output, and must
not be applied before taking the full marginals of K.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open scoped Classical
noncomputable section

abbrev Good (C S : Type) := (C × C) × S
abbrev Full (C S : Type) := (C × S) × (C × S)
abbrev Bad (C S : Type) := {x : Full C S // x.1.2 ≠ x.2.2}

variable {C S I V T : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T]

def incl (x : Good C S) : Full C S := ((x.1.1, x.2), (x.1.2, x.2))

theorem incl_injective : Function.Injective (incl (C := C) (S := S)) := by
  intro x y h
  exact congrArg (fun z : Full C S => ((z.1.1, z.2.1), z.1.2)) h

def restrictBlocks {A B : Type} (f : A → B) : (B → V) →ₗ[ℝ] (A → V) where
  toFun y i := y (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem push_get {A B : Type} [Fintype A] {f : A → B} (hf : Function.Injective f)
    (x : A → V) (a : A) : push f x (f a) = x a := by
  rw [push_apply]
  simp [hf.eq_iff]

theorem push_miss {A B : Type} [Fintype A] (f : A → B) (x : A → V)
    (b : B) (hb : ∀ i, f i ≠ b) : push f x b = 0 := by
  simp [push_apply, hb]

variable [Fintype C] [Fintype S]

theorem embed_bad (y : Good C S → V) (e : Bad C S) : push incl y e.val = 0 := by
  apply push_miss
  intro i he
  apply e.property
  rw [← he]
  rfl

theorem left_embed (y : Good C S → V) :
    push Prod.fst (push incl y) = goodLeft C S V y := by
  rw [← sum_atom y]
  simp only [map_sum, push_atom]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,b⟩,s⟩ _
  funext z
  change atom (a,s) _ z = ∑ c, atom ((a,b),s) _ ((z.1,c),z.2)
  cases z
  simp [atom_apply, and_assoc, ite_and, Finset.sum_ite_irrel]

theorem right_embed (y : Good C S → V) :
    push Prod.snd (push incl y) = goodRight C S V y := by
  rw [← sum_atom y]
  simp only [map_sum, push_atom]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,b⟩,s⟩ _
  funext z
  change atom (b,s) _ z = ∑ c, atom ((a,b),s) _ ((c,z.1),z.2)
  cases z
  simp [atom_apply, and_assoc, ite_and]

/-- An array is the sum of its good and exit arrays, both extended by zero. -/
theorem split_output [DecidableEq S] (z : Full C S → V) :
    z = push incl (restrictBlocks incl z) +
      push (Subtype.val : Bad C S → Full C S) (restrictBlocks Subtype.val z) := by
  funext x
  rw [Pi.add_apply]
  by_cases h : x.1.2 = x.2.2
  · have he : ∀ e : Bad C S, e.val ≠ x := by
      intro e he
      exact e.property (he.symm ▸ h)
    rw [push_miss Subtype.val _ _ he, add_zero]
    have hx : x = incl ((x.1.1,x.2.1),x.1.2) := by
      rcases x with ⟨⟨a,s⟩,b,t⟩
      change s = t at h
      subst t
      rfl
    exact (congrArg (push incl (restrictBlocks incl z)) hx).trans
      ((push_get incl_injective (restrictBlocks incl z) _).trans (congrArg z hx.symm)) |>.symm
  · let e : Bad C S := ⟨x,h⟩
    rw [embed_bad (restrictBlocks incl z) e, zero_add]
    exact (push_get (f := (Subtype.val : Bad C S → Full C S)) Subtype.val_injective
      (restrictBlocks Subtype.val z) e).symm

variable [Fintype I] (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
  (D : (S → V) →ₗ[ℝ] (S → V))

/-- Single-copy generator in the decomposition of Lemma 4.3. -/
def singleGen : (C × S → V) →ₗ[ℝ] (C × S → V) :=
  liftCore C D + ∑ i, (gain (p i) (put i) - LinearMap.id)

/-- The common term never leaves the good space. Interior terms may leave it. -/
def jointGen : (Good C S → V) →ₗ[ℝ] (Full C S → V) :=
  (push incl).comp (liftCore (C × C) D) +
    ∑ i, LinearMap.comp (pairGain (V := V) (p i) (put i) - LinearMap.id) (push incl)

def killedGen : (Good C S → V) →ₗ[ℝ] (Good C S → V) :=
  (restrictBlocks incl).comp (jointGen p put D)

def exitMap : (Good C S → V) →ₗ[ℝ] (Bad C S → V) :=
  (restrictBlocks Subtype.val).comp (jointGen p put D)

theorem single_apply (z : C × S → V) :
    singleGen p put D z = liftCore C D z + ∑ i, (gain (p i) (put i) z - z) := by
  simp only [singleGen, LinearMap.add_apply, sum_at, LinearMap.sub_apply, LinearMap.id_apply]

theorem joint_apply (y : Good C S → V) :
    jointGen p put D y = push incl (liftCore (C × C) D y) +
      ∑ i, (pairGain (p i) (put i) (push incl y) - push incl y) := by
  simp only [jointGen, LinearMap.add_apply, sum_at, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply]

/-- It suffices to identify the one-copy physical generator on single blocks. -/
theorem single_of_columns (L : (C × S → V) →ₗ[ℝ] (C × S → V))
    (hs : ∀ x v, L (atom x v) = liftCore C D (atom x v) +
      ∑ i, (weigh (p i x) (fun a => atom (put i x a) v) - atom x v)) :
    L = singleGen p put D := by
  apply LinearMap.ext
  intro z
  rw [← sum_atom z]
  simp only [map_sum, hs, single_apply, gain_atom]

theorem marginal_left (y : Good C S → V) :
    singleGen p put D (goodLeft C S V y) = push Prod.fst (jointGen p put D y) := by
  simp only [single_apply, joint_apply, map_add, map_sum, map_sub, pairGain_left,
    left_embed, goodLeft_lift]

theorem marginal_right (y : Good C S → V) :
    singleGen p put D (goodRight C S V y) = push Prod.snd (jointGen p put D y) := by
  simp only [single_apply, joint_apply, map_add, map_sum, map_sub, pairGain_right,
    right_embed, goodRight_lift]

theorem joint_total (tr : V →ₗ[ℝ] T) (hD : ∀ z, ∑ s, tr (D z s) = 0)
    (y : Good C S → V) : total _ tr (jointGen p put D y) = 0 := by
  simp only [joint_apply, map_add, map_sum, map_sub, total_pairGain, sub_self, Finset.sum_const_zero,
    add_zero, total_push]
  exact liftCore_total D tr hD y

/-- At each bad pair, the common part and all loss terms vanish separately. -/
theorem exit_eq (y : Good C S → V) (e : Bad C S) :
    exitMap p put D y e = ∑ i, pairGain (p i) (put i) (push incl y) e.val := by
  change jointGen p put D y e.val = _
  simp only [joint_apply, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, embed_bad, sub_zero, zero_add]

theorem exit_pos {P : V → Prop} (h : ConeLaws P) (hp : ∀ i x, p i x ∈ Set.Icc 0 1)
    {y : Good C S → V} (hy : ∀ g, P (y g)) (e : Bad C S) :
    P (exitMap p put D y e) := by
  rw [exit_eq]
  exact cone_sum h _ _ (fun i => pairGain_pos h (p i) (hp i) (put i) (push_pos h incl hy) e.val)

theorem split_joint [DecidableEq S] (y : Good C S → V) :
    jointGen p put D y = push incl (killedGen p put D y) +
      push Subtype.val (exitMap p put D y) :=
  split_output (jointGen p put D y)

theorem trace_balance [DecidableEq S] (tr : V →ₗ[ℝ] T) (hD : ∀ z, ∑ s, tr (D z s) = 0)
    (y : Good C S → V) :
    total _ tr (killedGen p put D y) + total _ tr (exitMap p put D y) = 0 := by
  have ht := joint_total p put D tr hD y
  rw [split_joint, map_add, total_push, total_push] at ht
  exact ht

end
end IsingStability.Stopped
