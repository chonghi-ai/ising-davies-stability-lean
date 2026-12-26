import Cov30Frozen
import Wing30Cov

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

open Wing
variable {V : Type} [Fintype V] [DecidableEq V] (μ : Spin V → ℝ) (z : Spin V) (i j : V)

def swing :=
  |two μ z i j / one μ z j - (one μ z i - two μ z i j) / (1-one μ z j)|

theorem one_interior (hμ : ∀ x, 0 < μ x) (hs : ∑ x, μ x = 1) :
    0 < one μ z j ∧ one μ z j < 1 := by
  have ha (x : Spin V) : 0 ≤ μ x * hit z j x := by
    unfold hit
    split <;> simp [le_of_lt (hμ x)]
  have hb (x : Spin V) : μ x * hit z j x ≤ μ x := by
    unfold hit
    split <;> simp [le_of_lt (hμ x)]
  constructor
  · exact Finset.sum_pos' (fun x _ => ha x)
      ⟨z,Finset.mem_univ _,by simp [hit,hμ]⟩
  refine lt_of_lt_of_eq (Finset.sum_lt_sum (fun x _ => hb x) ?_) hs
  refine ⟨fullFlip j z,Finset.mem_univ _,?_⟩
  have he : (fullFlip j z) j ≠ z j := by
    change Function.update z j (!(z j)) j ≠ z j
    rw [Function.update_self]
    cases z j <;> decide
  simp [hit,he,hμ]

theorem hit_var (hs : ∑ x, μ x = 1) :
    1 - (mean μ j)^2 = 4 * one μ z j * (1-one μ z j) := by
  have h₁ := hit_one μ z j hs
  have he : spinSign (z j) * mean μ j = 2 * one μ z j - 1 := by linarith
  have hu := congrArg (fun a : ℝ => a^2) he
  cases e : z j <;> rw [e] at hu <;> norm_num [spinSign] at hu <;> linarith

theorem hit_bound {R : ℝ} (hs : ∑ x, μ x = 1)
    (hc : 0 ≤ spinCov μ i j ∧ spinCov μ i j ≤ (1-(mean μ j)^2)*R) :
    |two μ z i j - one μ z i * one μ z j| ≤ one μ z j * (1-one μ z j) * R := by
  have h := hit_cov μ z i j hs
  change _ = |spinCov μ i j| at h
  rw [abs_of_nonneg hc.1] at h
  have he := hc.2
  rw [hit_var μ z j hs] at he
  linarith only [he,h]

theorem swing_bound {R : ℝ} (hμ : ∀ x, 0 < μ x) (hs : ∑ x, μ x = 1)
    (hc : 0 ≤ spinCov μ i j ∧ spinCov μ i j ≤ (1-(mean μ j)^2)*R) :
    swing μ z i j ≤ R := by
  obtain ⟨hx,hy⟩ := one_interior μ z j hμ hs
  have hg : 0 < 1-one μ z j := sub_pos.mpr hy
  have ht : two μ z i j / one μ z j - (one μ z i - two μ z i j) / (1-one μ z j) =
      (two μ z i j - one μ z i * one μ z j)/(one μ z j * (1-one μ z j)) := by
    field_simp
    ring
  rw [swing,ht,abs_div,abs_of_pos (mul_pos hx hg),div_le_iff₀ (mul_pos hx hg),mul_comm R]
  exact hit_bound μ z i j hs hc

end
end IsingStability.Stopped.DSS
