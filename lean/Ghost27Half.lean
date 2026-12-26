import Ghost27Directed

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

theorem E_directed (hr : r ≤ N) (d : ℕ) :
    E d N r = (directed d N r).filter (fun e => e.2.2 = true) := by
  ext e
  rw [E_mem,H_mem,Finset.mem_filter,directed_mem]
  constructor
  · rintro ⟨ha,hu,hv⟩
    exact ⟨⟨hu,hv⟩,ha.resolve_right (not_not.mpr (cube_sub d hr hv))⟩
  · exact fun ⟨hu,ha⟩ => ⟨Or.inl ha,hu⟩

theorem half_directed (hr : r ≤ N) (K : ℝ) (x : Spin (Vertex d N)) :
    logWt p0 q0 K (E d N r) x = logWt p0 q0 (K/2) (directed d N r) x := by
  let D := directed d N r
  let a (e : Label d N) := e.2.2 = true
  let f (e : Label d N) := K/2 * (spinSign (x (p0 e)) * spinSign (x (q0 e)))
  have hD (e : Label d N) (he : e ∈ D) : phaseMove e.1.val e.2 ∈ cube d N :=
    cube_sub d hr ((directed_mem e).mp he).2
  have hR (e : Label d N) (he : e ∈ D) : revLabel e (hD e he) ∈ D := by
    apply (directed_mem _).mpr
    rw [revLabel_value]
    exact ⟨((directed_mem e).mp he).2,((directed_mem e).mp he).1⟩
  have hs : (∑ e ∈ D.filter a, f e) = ∑ e ∈ D.filter (fun e => ¬a e), f e := by
    refine Finset.sum_bij' (fun e he => revLabel e (hD e (Finset.mem_filter.mp he).1))
      (fun e he => revLabel e (hD e (Finset.mem_filter.mp he).1)) ?_ ?_
      (fun _ _ => revLabel_invol _ _) (fun _ _ => revLabel_invol _ _) ?_
    · intro e he
      obtain ⟨hd,ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hR e hd,by simp only [a,revLabel]; simp [show e.2.2 = true from ha]⟩
    · intro e he
      obtain ⟨hd,ha⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hR e hd,by simpa [a,revLabel] using ha⟩
    · intro e he
      exact congrArg (K/2 * ·) (revLabel_sign _ x).symm
  rw [E_directed hr,logWt,logWt,← Finset.sum_filter_add_sum_filter_not D a f,← hs,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold f
  ring

end Susc.Free.SL
end
end IsingStability.Stopped
