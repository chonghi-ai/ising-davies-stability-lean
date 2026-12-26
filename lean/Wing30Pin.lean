import Ent30Defs
import BDPoint

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {V : Type} [DecidableEq V] (A : Finset V)
def view (x : Spin V) : Spin ↥A := fun i => x i.val
def fill (τ : Spin V) (a : Spin ↥A) : Spin V :=
  supportPatch (fun i => i ∈ A) τ a

theorem view_fill (τ : Spin V) (a : Spin ↥A) : view A (fill A τ a) = a :=
  funext fun i => supportPatch_pos _ _ _ _ i.property

theorem fill_out (τ : Spin V) (a : Spin ↥A) (i : V) (hi : i ∉ A) :
    fill A τ a i = τ i := supportPatch_neg _ _ _ _ hi

theorem fill_view {τ x : Spin V} (he : ∀ i, i ∉ A → x i = τ i) : fill A τ (view A x) = x := by
  funext i
  by_cases hi : i ∈ A
  · exact supportPatch_pos _ _ _ _ hi
  rw [fill_out _ _ _ _ hi, he i hi]

omit [DecidableEq V] in
theorem view_iff (x z : Spin V) : view A x = view A z ↔ ∀ i ∈ A, x i = z i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h _ i.property⟩

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def pin (x : Spin (TorusSite d L)) : ℝ :=
  if ∀ i, i ∉ I → x i = τ i then
    Real.exp (-β * graphEnergy torusNbr J h x) / frozenPartition J h β I τ else 0

theorem pin_fill (y : Spin ↥I) : pin J h β I τ (fill I τ y) = frozenGibbs J h β I τ y := by
  rw [pin,ite_eq_left (fill_out I τ y)]
  rfl

theorem pin_eval (F : Spin (TorusSite d L) → ℝ) :
    ∑ x, pin J h β I τ x * F x = ∑ y, frozenGibbs J h β I τ y * F (fill I τ y) := by
  symm
  apply Fintype.sum_of_injective (fill I τ) (Function.LeftInverse.injective (view_fill I τ))
  · intro x hx
    rw [pin, ite_eq_right (fun he => hx ⟨view I x,fill_view I he⟩),zero_mul]
  intro y
  rw [pin_fill]

theorem pin_nn (x : Spin (TorusSite d L)) : 0 ≤ pin J h β I τ x := by
  unfold pin
  split
  · exact (div_pos (Real.exp_pos _) (frozenPartition_pos _ _ _ _ _)).le
  exact le_rfl

theorem pin_one : ∑ x, pin J h β I τ x = 1 := by
  simpa only [mul_one,frozenGibbs_sum] using pin_eval J h β I τ (fun _ => 1)

end
end IsingStability.Stopped.Wing
