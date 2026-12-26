import Wing30Cov
import Wing30Condition
import Rows29Uniform

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} {J h β : ℝ}

def Compare (d L : ℕ) (J h β : ℝ) : Prop :=
  ∀ I : Finset (TorusSite d L), ∀ τ : Spin (TorusSite d L), ∀ i j : ↥I, i ≠ j →
    |(∑ x, frozenGibbs J h β I τ x * (spinSign (x i) * spinSign (x j))) -
     (∑ x, frozenGibbs J h β I τ x * spinSign (x i)) *
     (∑ x, frozenGibbs J h β I τ x * spinSign (x j))| ≤ Susc.corr J β i.val j.val

theorem pin_cov (hc : Compare d L J h β) (I : Finset (TorusSite d L))
    (τ : Spin (TorusSite d L)) {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) :
    |pair (pin J h β I τ) i j - mean (pin J h β I τ) i * mean (pin J h β I τ) j|
      ≤ Susc.corr J β i j := by
  have ht := hc I τ ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hn (congrArg Subtype.val he))
  unfold pair mean
  simp only [pin_eval,fill,supportPatch_pos _ _ _ i hi,supportPatch_pos _ _ _ j hj]
  exact ht

theorem pair_cost (hc : Compare d L J h β) (I : Finset (TorusSite d L))
    (τ z : Spin (TorusSite d L)) {i j : TorusSite d L} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) :
    |two (pin J h β I τ) z i j - one (pin J h β I τ) z i * one (pin J h β I τ) z j|
      ≤ Susc.corr J β i j / 4 := by
  have hu := pin_cov hc I τ hi hj hn
  rw [← hit_cov _ z _ _ (pin_one _ _ _ _ _)] at hu
  linarith only [hu]

end
end IsingStability.Stopped.Wing
