import Cut27Count
import Cut27Graph
import Ghost27Site
import Ghost27Free
import Plus27Compare
import Plus27Mono

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d N n r : ℕ} {J β : ℝ}
theorem zero_in (d s : ℕ) : (0 : PhaseSite d) ∈ cube d s :=
  (cube_mem _).mpr fun _ => by simp

theorem plus_out (hJ : 0 ≤ J) (hb : 0 ≤ β) (hn : n+(r+2) ≤ N)
    (v : ↥(cube d N)) (hv : v.val ∈ cube d (r+2)) :
    corr p0 q0 (β*J) (H d N) (some v) none ≤ boxPlus d J β n := by
  rw [ghost_site]
  apply sitePlus_le hJ hb
  intro j
  have he := embed_val v j
  have ht := abs_le.mp ((cube_mem v.val).mp hv j)
  omega

theorem one_term (hJ : 0 ≤ J) (hb : 0 ≤ β) (hn : n+(r+2) ≤ N)
    (o : ↥(cube d N)) (ho : o.val = 0) (e : Label d N) (he : e ∈ cross d N (r+1)) :
    Real.tanh (β*J) * corr p0 q0 (β*J) (E d N (r+1)) (some o) (left (r+1) e) *
      corr p0 q0 (β*J) (H d N) (right (r+1) e) none ≤
    Real.tanh (β*J) * finiteCorr (β*J) (cube d (r+1)) 0 (slot (r+1) e).1 * boxPlus d J β n := by
  obtain ⟨u,v,hl,hr,hf,hu,hv⟩ := cross_vertices (by omega : r+2 ≤ N) he
  have ho' : o.val ∈ cube d (r+1) := ho.symm ▸ zero_in _ _
  rw [hl,hr,ghost_free _ (by omega : r+1 ≤ N) o u ho' hu,ho,hf]
  exact mul_le_mul_of_nonneg_left (plus_out hJ hb hn v hv)
    (mul_nonneg (tanh_bounds (mul_nonneg hb hJ)).1 (finiteCorr_nonneg (mul_nonneg hb hJ) _ _ _))

/-- The larger box may have any additional margin. -/
theorem cut_cross (hJ : 0 ≤ J) (hb : 0 ≤ β) (hn : n+(r+2) ≤ N) (d : ℕ) :
    boxPlus d J β N ≤ Real.tanh (β*J) * (∑ e ∈ cross d N (r+1),
      finiteCorr (β*J) (cube d (r+1)) 0 (slot (r+1) e).1) * boxPlus d J β n := by
  let o : ↥(cube d N) := ⟨0,zero_in d N⟩
  have hr : r+1 ≤ N := by omega
  have ha : inside (r+1) (some o) := zero_in _ _
  have h := simon_lieb (mul_nonneg hb hJ) ha (b := none) (fun h => h)
    (show E d N (r+1) ⊆ H d N from Finset.filter_subset _ _) (inside_internal hr) (touches hr)
  simp only [orient] at h
  rw [ghost_centre J β o rfl] at h
  rw [Finset.mul_sum,Finset.sum_mul]
  exact h.trans (Finset.sum_le_sum (one_term hJ hb hn o rfl))

end
end IsingStability.Stopped.Susc.Free.SL
