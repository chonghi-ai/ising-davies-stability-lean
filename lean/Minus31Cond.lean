import Minus31Expand
import Minus31Mono

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (p q : L → V) (b : V) (E : Finset L)

variable (K h : ℝ)

theorem layer {I D : Finset L} {S : Finset V} {o : V} (ho : o ∈ S) (hb : b ∉ S)
    (hi : ∀ e ∈ I, p e ∈ S ∧ q e ∈ S)
    (hd : ∀ e ∈ D, p e ∉ S ∧ q e ∉ S)
    (he : Disjoint D I) :
    (∑ B ∈ I.powerset, part p q b K h (fun x => spinSign (x o)) (D ∪ B)) =
      mean (energy p q K h I) (fun x => spinSign (x o)) *
        ∑ B ∈ I.powerset, part p q b K h (fun _ => 1) (D ∪ B) := by
  apply mul_left_cancel₀ (show Real.exp (-K)^I.card ≠ 0 by positivity)
  rw [expand _ _ _ _ _ _ _ _ he, mul_left_comm, expand _ _ _ _ _ _ _ _ he]
  simp only [one_mul]
  apply sample S
  · intro x y
    have hs : FK.Sat p q D (setIn S x y) ↔ FK.Sat p q D x := by
      apply forall_congr' fun e => forall_congr' fun h' => ?_
      simp only [setIn,(hd e h').1,(hd e h').2,↓reduceIte]
    rw [boundary,boundary,hs, show setIn S x y b = x b by simp [setIn,hb]]
  · intro x y
    have hl (x y) : logWt p q K I (setIn S x y) = logWt p q K I y := by
      refine Finset.sum_congr rfl fun e h' => ?_
      simp only [setIn,(hi e h').1,(hi e h').2,↓reduceIte]
    have hs : (∑ i,spinSign (setIn S x y i)) + (∑ i,spinSign (setIn S y x i)) =
        (∑ i,spinSign (x i)) + (∑ i,spinSign (y i)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold setIn
      split <;> first | rfl | exact add_comm _ _
    unfold energy
    rw [hl,hl]
    linarith only [congrArg (h * ·) hs]
  · exact fun x y => by simp [setIn,ho]

theorem conditional (o : V) {S : Finset V} (ho : o ∈ S) (hb : b ∉ S) :
    (∑ A ∈ FK.fiber p q E b S, part p q b K h (fun x => spinSign (x o)) A) =
      mean (energy p q K h (FK.inner p q E S)) (fun x => spinSign (x o)) *
        ∑ A ∈ FK.fiber p q E b S, part p q b K h (fun _ => 1) A := by
  let I := FK.inner p q E S
  have hI : I ⊆ E := Finset.filter_subset _ _
  have hi : ∀ e ∈ I, p e ∈ S ∧ q e ∈ S := fun _ he => (Finset.mem_filter.mp he).2
  rw [FK.fiber, Finset.sum_filter, Finset.sum_filter, FK.split_subsets hI, FK.split_subsets hI,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hz (B) (h' : B ∈ I.powerset) : FK.zone p q b (D ∪ B) = S ↔ FK.zone p q b D = S :=
    FK.zone_union hb (fun e he => hi e (Finset.mem_powerset.mp h' he))
  by_cases hu : FK.zone p q b D = S
  · have ho' := FK.zone_outside hu (Finset.mem_powerset.mp hD)
    have he : Disjoint D I := Finset.disjoint_left.mpr fun i hi' hj => (ho' i hi').1 (hi i hj).1
    rw [Finset.sum_congr rfl (fun B hB => ite_eq_left ((hz B hB).mpr hu)),
      Finset.sum_congr rfl (fun B hB => ite_eq_left ((hz B hB).mpr hu))]
    exact layer p q b K h ho hb hi ho' he
  rw [Finset.sum_eq_zero (fun B hB => ite_eq_right (mt (hz B hB).mp hu)),
    Finset.sum_eq_zero (fun B hB => ite_eq_right (mt (hz B hB).mp hu)),mul_zero]

end
end IsingStability.Stopped.Susc.Free.SL.Minus
