import Censor31Site

set_option autoImplicit false
namespace IsingStability.Stopped.Censor
noncomputable section

variable {d L : ℕ} (J h β : ℝ)

theorem update_order {x y : Spin (TorusSite d L)} (hxy : x ≤ y) (i : TorusSite d L)
    {b c : Bool} (he : b ≤ c) : Function.update x i b ≤ Function.update y i c := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact he
  simp only [Function.update_of_ne hj]
  exact hxy j

theorem refresh_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (i : TorusSite d L) {f : Obs d L}
    (hf : Monotone f) : Monotone (refresh J h β i f) := by
  intro x y he
  have h0 := (torusProb_mem J h β i x).1
  have h1 := (torusProb_mem J h β i x).2
  have h2 := torusProb_mono J h β hJ hb i he
  have h3 := hf (update_order (le_refl y) i (Bool.false_le true))
  simp only [refresh, weigh,smul_eq_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (hf (update_order he i (le_refl true))) h0)
    (mul_le_mul_of_nonneg_left (hf (update_order he i (le_refl false))) (sub_nonneg.mpr h1)))
  linarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]

theorem queue_mono (hJ : 0 ≤ J) (hb : 0 ≤ β) (w : List (TorusSite d L)) {f : Obs d L}
    (hf : Monotone f) : Monotone (queue J h β w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact refresh_mono J h β hJ hb i ih

/-- The first update in the schedule acts last on test functions.
    Marks at each selected site are integrated before comparison. -/
theorem censor (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {v w : List (TorusSite d L)} (hv : v.Sublist w)
    {u f : Obs d L} (hu : Monotone u) (hf : Monotone f) :
    pair J h β u (queue J h β w f) ≤ pair J h β u (queue J h β v f) := by
  induction hv generalizing u with
  | slnil => exact le_rfl
  | cons i _ ih =>
    rw [queue]
    exact (single J h β hl i hu (queue_mono J h β hJ hb _ hf)).trans (ih hu)
  | cons_cons i _ ih =>
    rw [queue,queue,adjoint J h β hl,adjoint J h β hl]
    exact ih (refresh_mono J h β hJ hb i hu)

def atom (x : Spin (TorusSite d L)) : Obs d L :=
  fun y => if y = x then (gibbsProb J h β x)⁻¹ else 0

theorem pair_atom (x : Spin (TorusSite d L)) (f : Obs d L) :
    pair J h β (atom J h β x) f = f x := by
  simp [pair,atom, (gibbsProb_pos J h β x).ne']

theorem top_mono : Monotone (atom J h β (fun _ : TorusSite d L => true)) := by
  intro x y hxy
  by_cases hx : x = fun _ => true
  · subst x
    rw [le_antisymm hxy (fun i => Bool.le_true (y i))]
  rw [atom,ite_eq_right hx,atom]
  split
  · exact (inv_pos.mpr (gibbsProb_pos _ _ _ _)).le
  exact le_rfl

theorem bottom_mono : Monotone (-(atom J h β (fun _ : TorusSite d L => false))) := by
  intro x y hxy
  simp only [Pi.neg_apply, neg_le_neg_iff]
  by_cases hy : y = fun _ => false
  · subst y
    rw [le_antisymm hxy (fun i => Bool.false_le (x i))]
  rw [atom,ite_eq_right hy,atom]
  split
  · exact (inv_pos.mpr (gibbsProb_pos _ _ _ _)).le
  exact le_rfl

theorem pair_neg (u f : Obs d L) : pair J h β (-u) f = -pair J h β u f := by
  simp only [pair,Pi.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib]

theorem endpoints {f g : Obs d L}
    (ht : ∀ u : Obs d L, Monotone u → pair J h β u f ≤ pair J h β u g) :
    f (fun _ => true) ≤ g (fun _ => true) ∧ g (fun _ => false) ≤ f (fun _ => false) := by
  constructor
  · simpa only [pair_atom] using ht _ (top_mono J h β)
  simpa only [pair_neg,pair_atom,neg_le_neg_iff] using ht _ (bottom_mono J h β)

theorem word (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    {v w : List (TorusSite d L)} (hv : v.Sublist w) {f : Obs d L} (hf : Monotone f) :
    queue J h β w f (fun _ => true) ≤ queue J h β v f (fun _ => true) ∧
    queue J h β v f (fun _ => false) ≤ queue J h β w f (fun _ => false) :=
  endpoints J h β (fun _ hu => censor J h β hl hJ hb hv hu hf)

end
end IsingStability.Stopped.Censor

