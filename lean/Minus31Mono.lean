import Minus31Law

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V]
variable (p q : L → V) (b : V) (E : Finset L)

variable {K h : ℝ}

theorem ferro (hK : 0 ≤ K) (hh : 0 ≤ h) :
    Twin (energy p q K h E) := by
  apply twin_plus (H := logWt p q K E) (H' := fun x => h * ∑ i, spinSign (x i))
  · exact twin_sum E (fun e x => K * FK.sgn (p e) (q e) x)
      (fun e _ => twin_term (FK.sgn_sign _ _) hK)
  simp_rw [Finset.mul_sum]
  exact twin_sum _ (fun i x => h*spinSign (x i)) (fun i _ => twin_term (sign_at i) hh)

variable [DecidableEq L]
theorem mono (hK : 0 ≤ K) (hh : 0 ≤ h) {D : Finset L} (hd : D ⊆ E)
    {f : Spin V → ℝ} (hf : Sign f) :
    mean (energy p q K h D) f ≤ mean (energy p q K h E) f := by
  suffices hu : ∀ S : Finset L, mean (energy p q K h D) f ≤ mean (energy p q K h (S ∪ D)) f by
    simpa only [Finset.union_eq_left.mpr hd] using hu E
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S _ ih =>
    rw [Finset.insert_union]
    by_cases he : e ∈ S ∪ D
    · rw [Finset.insert_eq_of_mem he]
      exact ih
    have up {B : Finset L} (hb : e ∉ B) :
        mean (energy p q K h B) f ≤ mean (energy p q K h (insert e B)) f := by
      have eq : energy p q K h (insert e B) =
          fun x => energy p q K h B x + K * FK.sgn (p e) (q e) x := by
        funext x
        rw [energy,logWt,Finset.sum_insert hb,energy,logWt,FK.sgn]
        ring
      rw [eq]
      exact add_interaction (ferro p q B hK hh) hf (FK.sgn_sign _ _) hK
    exact ih.trans (up he)

end
end IsingStability.Stopped.Susc.Free.SL.Minus

