import Ghost27Half

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

/-- The inner labels acquire weight one half in the double count. The exterior
labels remain at full weight, including the two exits along a singleton axis. -/
theorem full_double (K : ℝ) (x : Spin (Vertex d N)) :
    2 * logWt p0 q0 K (H d N) x =
      ∑ e : Label d N, K * (spinSign (x (p0 e)) *
        (spinSign (x (q0 e)) + if phaseMove e.1.val e.2 ∈ cube d N then 0 else spinSign (x none))) := by
  let P (e : Label d N) := phaseMove e.1.val e.2 ∈ cube d N
  let F (e : Label d N) := K * (spinSign (x (p0 e)) * spinSign (x (q0 e)))
  let X := Finset.univ.filter (fun e => ¬P e)
  have hu : E d N N ∪ X = H d N := by
    ext e
    rw [Finset.mem_union,E_mem,H_mem,Finset.mem_filter]
    simp only [Finset.mem_univ,e.1.property,P,true_and]
    tauto
  have hd : Disjoint (E d N N) X := by
    apply Finset.disjoint_left.mpr
    intro e he hx
    exact (Finset.mem_filter.mp hx).2 ((E_mem e).mp he).2.2
  have he : logWt p0 q0 K (H d N) x =
      logWt p0 q0 (K/2) (directed d N N) x + ∑ e ∈ X, F e := by
    rw [← half_directed le_rfl,← hu,logWt,Finset.sum_union hd]
    rfl
  have hdir : directed d N N = Finset.univ.filter P := by
    ext e
    rw [directed_mem,Finset.mem_filter]
    simp [P,e.1.property]
  rw [he,logWt,hdir]
  unfold X
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : P e
  · simp only [h,not_true_eq_false,↓reduceIte,show phaseMove e.1.val e.2 ∈ cube d N from h]
    ring
  · have hn : phaseMove e.1.val e.2 ∉ cube d N := h
    simp only [F,h,hn,not_false_eq_true,↓reduceIte,q0,↓reduceDIte]
    ring

end Susc.Free.SL
end
end IsingStability.Stopped
