import Cov30Weights

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

def addSpin (i : V) (b : Bool) (j : V) := g j + spinSign b * J i j

omit [Fintype V] in
theorem energy_pin (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
    {i : V} (hi : i ∈ S) (x : Spin V) (b : Bool) :
    energy J S g (Function.update x i b) =
    g i * spinSign b + energy J (S.erase i) (addSpin J g i b) x := by
  let y := Function.update x i b
  let T := S.erase i
  let D (a j : V) := J a j * spinSign (y a) * spinSign (y j)
  let O (a j : V) := J a j * spinSign (x a) * spinSign (x j)
  let R (j : V) := spinSign b * J i j * spinSign (x j)
  have hy : y i = b := Function.update_self _ _ _
  have hx (j : V) (hj : j ∈ T) : y j = x j :=
    Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have he (F : V → ℝ) : (∑ j ∈ S, F j) = F i + ∑ j ∈ T, F j :=
    (Finset.add_sum_erase S F hi).symm
  have hor : (∑ j ∈ S, D i j) = ∑ j ∈ T, R j := by
    rw [he,show D i i = 0 by simp [D,hd],zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold D R
    rw [hy,hx j hj]
    ring
  have hrest : (∑ a ∈ T, ∑ j ∈ S, D a j) =
      (∑ a ∈ T, R a) + ∑ a ∈ T, ∑ j ∈ T, O a j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [he]
    congr 1
    · unfold D R
      rw [hy,hx a ha,hs a i]
      ring
    exact Finset.sum_congr rfl fun j hj => by unfold D O; rw [hx a ha,hx j hj]
  have hf : (∑ j ∈ T, addSpin J g i b j * spinSign (x j)) =
      (∑ j ∈ T, g j * spinSign (y j)) + ∑ j ∈ T, R j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold addSpin R; rw [hx j hj,add_mul]
  change (∑ a ∈ S, ∑ j ∈ S, D a j)/2 + (∑ j ∈ S, g j * spinSign (y j)) =
    g i * spinSign b + ((∑ a ∈ T, ∑ j ∈ T, O a j)/2 +
      ∑ j ∈ T, addSpin J g i b j * spinSign (x j))
  rw [he,hor,hrest,hf,he (fun j => g j * spinSign (y j)),hy]
  ring

omit [Fintype V] [DecidableEq V] in
theorem energy_congr {f : V → ℝ} (he : ∀ i ∈ S, g i = f i) :
    energy J S g = energy J S f := by
  funext x
  unfold energy
  rw [Finset.sum_congr (s₂ := S) rfl (show ∀ i ∈ S, g i * spinSign (x i) =
    f i * spinSign (x i) from fun i hi => by rw [he i hi])]

end
end IsingStability.Stopped.DSS
