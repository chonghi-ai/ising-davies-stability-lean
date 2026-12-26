import FrozenGibbs
import ClassicalWords

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

abbrev Obs (d L : ℕ) := Spin (TorusSite d L) → ℝ

def last (I : Finset (TorusSite d L)) (i : ↥I) (T : ℝ) : Obs d L :=
  fun x => evolveAt (heatQ (frozenProb J h β I x)) T (spinObs i) (fun j => x j.val)

def refresh (i : TorusSite d L) (f : Obs d L) : Obs d L :=
  fun x => weigh (torusProb J h β i x) (fun b => f (Function.update x i b))

def pair (u f : Obs d L) : ℝ := ∑ x, gibbsProb J h β x * u x * f x

def queue : List (TorusSite d L) → Obs d L → Obs d L
  | [], f => f
  | i :: w, f => refresh J h β i (queue w f)

def part (I : Finset (TorusSite d L)) : Obs d L →L[ℝ] Obs d L where
  toFun f x := ∑ i ∈ I, (refresh J h β i f x - f x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, refresh, weigh, smul_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by abel)
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, refresh, weigh, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  cont := by
    apply continuous_pi
    intro x
    apply continuous_finsetSum
    intro i _
    unfold refresh weigh
    fun_prop

theorem part_apply (I : Finset (TorusSite d L)) (f : Obs d L) (x : Spin (TorusSite d L)) :
    part J h β I f x = ∑ i ∈ I, (refresh J h β i f x - f x) := rfl

theorem part_full :
    part (d := d) (L := L) J h β Finset.univ = heatQ (torusProb J h β) := by
  ext f x
  rfl

end
end IsingStability.Stopped.Censor

