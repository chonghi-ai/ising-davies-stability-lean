import Plus27Site

/-! # Griffiths monotonicity for labelled families of sign interactions -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {V L : Type} [Fintype V] [DecidableEq V]
    {f H : Spin V → ℝ} {p : L → Spin V → ℝ} {w : L → ℝ} {u t : ℝ}

def exponent (E : Finset L) (p : L → Spin V → ℝ) (w : L → ℝ) (u : ℝ) (x : Spin V) :=
  ∑ i ∈ E, (u * w i) * p i x

theorem exponent_twin (E : Finset L) (hp : ∀ i, Sign (p i)) (hw : ∀ i, 0 ≤ w i)
    (hu : 0 ≤ u) : Twin (exponent E p w u) :=
  twin_sum E (fun i x => u*w i * p i x) fun i _ => twin_term (hp i) (mul_nonneg hu (hw i))

theorem exponent_pos (E : Finset L) (hp : ∀ i, Sign (p i)) (hw : ∀ i, 0 ≤ w i)
    (hu : 0 ≤ u) (hf : Sign f) : 0 ≤ mean (exponent E p w u) f := by
  have ht : Twin (fun x => exponent E p w u x / 2) := by
    refine Eq.mpr (congrArg Twin ?_) (exponent_twin E hp hw (show 0 ≤ u/2 by positivity))
    funext x
    rw [exponent,Finset.sum_div,exponent]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  exact div_nonneg (positive_half ht _ hf) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem exponent_increase (E : Finset L) (hp : ∀ i, Sign (p i)) (hw : ∀ i, 0 ≤ w i)
    (hu : 0 ≤ u) (hf : Sign f) (h : Twin H) :
    mean H f ≤ mean (fun x => H x + exponent E p w u x) f := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [exponent]
  | @insert i E hi ih =>
    have he (x) : H x + exponent (insert i E) p w u x =
        H x + exponent E p w u x + (u*w i)*p i x := by
      rw [exponent,Finset.sum_insert hi,add_comm (u*w i * _),← add_assoc,exponent]
    apply ih.trans
    simp only [mean,he]
    exact add_interaction (twin_plus h (exponent_twin E hp hw hu)) hf (hp i)
      (mul_nonneg hu (hw i))

theorem exponent_mono (E : Finset L) (hp : ∀ i, Sign (p i)) (hw : ∀ i, 0 ≤ w i)
    (hu : 0 ≤ u) (ht : u ≤ t) (hf : Sign f) :
    mean (exponent E p w u) f ≤ mean (exponent E p w t) f := by
  have he : (fun x => exponent E p w u x + exponent E p w (t-u) x) = exponent E p w t := by
    funext x
    simp only [exponent,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have ha := exponent_increase E hp hw (sub_nonneg.mpr ht) hf (exponent_twin E hp hw hu)
  rwa [he] at ha

end Susc.Free.SL
end
end IsingStability.Stopped
