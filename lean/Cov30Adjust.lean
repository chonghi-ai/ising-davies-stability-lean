import Cov30Core

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

variable (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) {i : V} (hi : i ∈ S)
include hs hd hi

theorem mag_add (o : V) (h : V → ℝ) :
    mag J S (g+h) o =
      coord J S (g+Function.update h i 0) i o (Real.exp (2*h i)) := by
  have he : ∀ j ∈ S.erase i, (g+Function.update h i 0) j = (g+h) j := by
    intro j hj
    simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [mag_coord J S _ hs hd hi o he]
  simp

theorem mag_remove (o : V) (h : V → ℝ) :
    mag J S h o =
      coord J S (Function.update h i 0) i o (Real.exp (2*h i)) := by
  simpa using mag_add J S 0 hs hd hi o h

theorem shift_compare {h : V → ℝ} (hc : Compare J S h) {o : V} (ho : o ∈ S)
    (H : ℝ) (hH : 0 < H) :
    0 ≤ coord J S (g+h) i o H + coord J S (-g+h) i o H⁻¹ ∧
    coord J S (g+h) i o H + coord J S (-g+h) i o H⁻¹ ≤ 2 * coord J S h i o 1 := by
  let f := Function.update g i (g i + Real.log H / 2)
  have hf (j : V) (hj : j ∈ S.erase i) : f j = g j :=
    Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have hp : mag J S (f+h) o = coord J S (g+h) i o H := by
    rw [mag_coord J S (g+h) hs hd hi o (f := f+h) (fun j hj => by simp [hf j hj])]
    rw [show 2*((f+h) i - (g+h) i) = Real.log H by simp [f]; ring,Real.exp_log hH]
  have hn : mag J S (-f+h) o = coord J S (-g+h) i o H⁻¹ := by
    rw [mag_coord J S (-g+h) hs hd hi o (f := -f+h) (fun j hj => by simp [hf j hj])]
    rw [show 2*((-f+h) i - (-g+h) i) = -Real.log H by simp [f]; ring,Real.exp_neg,Real.exp_log hH]
  rw [← hp,← hn,← mag_one J S h hs hd hi o]
  exact hc f o ho

end
end IsingStability.Stopped.DSS
