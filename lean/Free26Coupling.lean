import Free26Growth

/-! # Monotonicity in the scalar coupling, including the free boundary thermodynamic limit -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

variable {V : Type} [Fintype V] [DecidableEq V] {K t : ℝ}

theorem twin_plus {H H' : Spin V → ℝ} (h : Twin H) (h' : Twin H') :
    Twin (fun x => H x + H' x) := by
  intro z K₀ hk
  refine Eq.mpr (congrArg Positive ?_) (h' z _ (h z _ hk))
  funext x
  ring

def mean (H : Spin V → ℝ) (f : Spin V → ℝ) :=
  (∑ x, f x * Real.exp (H x)) / (∑ x, Real.exp (H x))

theorem strengthen {H f : Spin V → ℝ} (h : Twin H) (hf : Sign f) (ht : 0 ≤ t)
    (E : Finset (V × V)) :
    mean H f ≤ mean (fun x => H x + field t E x) f := by
  induction E using Finset.induction_on with
  | empty => simp [field]
  | @insert p E hp ih =>
    apply ih.trans
    have he (x : Spin V) : H x + field t (insert p E) x =
        H x + field t E x + t/2 * (spinSign (x p.1) * spinSign (x p.2)) := by
      rw [field,Finset.sum_insert hp,add_comm (t/2 * _),← add_assoc,field]
    simp only [mean,he]
    exact add_interaction (twin_plus h (field_twin ht E)) hf
      ((sign_at p.1).mul (sign_at p.2)) (by positivity)

theorem pair_coupling (hK : 0 ≤ K) (h : K ≤ t) (E : Finset (V × V)) (i j : V) :
    pair K E i j ≤ pair t E i j := by
  have he : (fun x => field K E x + field (t-K) E x) = field t E := by
    funext x
    simp only [field,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hu := strengthen (field_twin hK E) ((sign_at i).mul (sign_at j))
    (sub_nonneg.mpr h) E
  rw [he] at hu
  exact hu

variable {d : ℕ}

theorem finiteCorr_coupling (hK : 0 ≤ K) (h : K ≤ t) (B : Finset (PhaseSite d))
    (x y : PhaseSite d) :
    finiteCorr K B x y ≤ finiteCorr t B x y := by
  unfold finiteCorr
  split_ifs <;> first | exact pair_coupling hK h _ _ _ | exact le_rfl

theorem limit_coupling (hK : 0 ≤ K) (h : K ≤ t) (z : PhaseSite d) :
    G K z ≤ G t z := by
  apply ciSup_le
  intro A
  exact (finiteCorr_coupling hK h A 0 z).trans (finiteCorr_le t A _ _)

theorem nonsummable_mono (hK : 0 ≤ K) (h : K ≤ t)
    (hu : ¬Summable (G (d := d) K)) : ¬Summable (G (d := d) t) :=
  fun he => hu (he.of_nonneg_of_le (limit_nonneg hK) (limit_coupling hK h))

end Susc.Free
end
end IsingStability.Stopped
