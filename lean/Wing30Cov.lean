import Wing30Atoms

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (p : Spin V → ℝ) (z : Spin V) (i j : V)
def mean (i : V) := ∑ x, p x * spinSign (x i)
def pair (i j : V) := ∑ x, p x * (spinSign (x i) * spinSign (x j))

theorem hit_one (h : ∑ x, p x = 1) :
    2 * one p z i = 1 + spinSign (z i) * mean p i := by
  unfold one mean
  rw [← h,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold hit
  cases x i <;> cases z i <;> norm_num [spinSign] <;> ring

theorem hit_two (h : ∑ x, p x = 1) :
    4 * two p z i j =
      1 + spinSign (z i) * mean p i + spinSign (z j) * mean p j +
        spinSign (z i) * spinSign (z j) * pair p i j := by
  unfold two mean pair
  rw [← h]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hu (k : V) : hit z k x = (1 + spinSign (z k) * spinSign (x k)) / 2 := by
    unfold hit
    cases x k <;> cases z k <;> norm_num [spinSign]
  rw [hu i,hu j]
  ring

theorem hit_cov (h : ∑ x, p x = 1) :
    4 * |two p z i j - one p z i * one p z j| = |pair p i j - mean p i * mean p j| := by
  have he : 4 * (two p z i j - one p z i * one p z j) =
      spinSign (z i) * spinSign (z j) * (pair p i j - mean p i * mean p j) := by
    have hm := congrArg₂ (· * ·) (hit_one p z i h) (hit_one p z j h)
    linarith only [hm,hit_two p z i j h]
  have hu (a : Bool) : |spinSign a| = 1 := by cases a <;> norm_num [spinSign]
  simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4), hu, one_mul] using congrArg abs he

end
end IsingStability.Stopped.Wing
