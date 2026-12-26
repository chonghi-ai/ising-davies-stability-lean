import Proposition37
import SmallUniform

/-!
# A common prefactor for every torus size

The finite collection of smaller sizes can force a smaller threshold
and a slower rate. Their coefficient 4 is already at most 8 times the
volume. Thus the numerical prefactor 8 works on the entire range.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def SizeEstimate (d L : ℕ) (J h β κ H ε c : ℝ) : Prop :=
  AllPerturbations d L J h β κ ε H (8 * ((L^d : ℕ) : ℝ)) c

def UniformStability (d : ℕ) (J h β κ H : ℝ) : Prop :=
  ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
    SizeEstimate d L J h β κ H ε c

structure CriterionConclusion (d R : ℕ) (J h β κ H T threshold : ℝ) : Prop where
  positive : 0 < threshold ∧ 0 < Real.log 2 / T
  large : ∀ L : ℕ, 2*R+3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ threshold →
    SizeEstimate d L J h β κ H ε (Real.log 2 / T)
  uniform : UniformStability d J h β κ H

theorem small_size_estimate {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (H : ℝ) (hH : 0 < H) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      SizeEstimate d L J h β κ H ε c := by
  obtain ⟨T,ε₀,hT,he₀,hb⟩ := (fixed_volume_stability (d := d) hl J h β κ hJ hβ hk H hH).2
  have hp : 0 < L := by omega
  have hn : (1:ℝ) ≤ ((L^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero d hp.ne')
  refine ⟨ε₀,_,he₀,div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hT,?_⟩
  intro ε he hε
  exact allPerturbations_mono d L J h β κ ε H (by norm_num : (0:ℝ) ≤ 4)
    (by linarith only [hn]) le_rfl (hb ε he hε)

theorem criterion_of_large (d R : ℕ) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
    (H : ℝ) (hH : 0 < H) (T : ℝ) (hT : 0 < T) (threshold : ℝ) (hp : 0 < threshold)
    (hl : ∀ L : ℕ, 2*R+3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ threshold →
      SizeEstimate d L J h β κ H ε (Real.log 2 / T)) :
    CriterionConclusion d R J h β κ H T threshold := by
  have hc := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hT
  refine ⟨⟨hp,hc⟩,hl,?_⟩
  let P := fun (L : ℕ) (ε c : ℝ) => SizeEstimate d L J h β κ H ε c
  refine uniform_of_small_large P (2*R+3) ?_
    (fun _ hL _ => small_size_estimate hL J h β κ hJ hβ hk H hH)
    ⟨threshold,_,hp,hc,fun L _ => hl L⟩
  intro L _ ε _ c c' hrate hmix
  exact allPerturbations_mono d L J h β κ ε H
    (by positivity : (0:ℝ) ≤ 8 * ((L^d : ℕ) : ℝ)) le_rfl hrate hmix

end
end IsingStability.Stopped
