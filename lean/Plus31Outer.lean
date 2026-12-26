import Plus31Project

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

open SL
variable {d R : ℕ}

theorem ghost_iff (i : ↥(phaseCube d R)) (k : Fin d × Bool) :
    phaseMove (chart d R i).val k ∈ cube d R ↔ torusMove i.val k ∈ phaseCube d R := by
  rw [chart_val,← phaseEmbed_move,cube_mem,phaseCube_mem]
  exact forall_congr' fun j => by rw [abs_le]; unfold phaseEmbed; omega

def exits (d R : ℕ) := Finset.univ.filter
  (fun a : SL.Label d R => phaseMove a.1.val a.2 ∉ cube d R)

theorem split_log (K : ℝ) (x : Spin (SL.Vertex d R)) :
    logWt p0 q0 K (H d R) x = logWt p0 q0 K (E d R R) x + logWt p0 q0 K (exits d R) x := by
  have he : H d R = E d R R ∪ exits d R := by
    ext a
    rw [Finset.mem_union,E_mem,H_mem,exits,Finset.mem_filter]
    simp only [Finset.mem_univ,a.1.property,true_and]
    tauto
  have hd : Disjoint (E d R R) (exits d R) :=
    Finset.disjoint_left.mpr fun _ h g => (Finset.mem_filter.mp g).2 ((E_mem _).mp h).2.2
  rw [he,logWt,Finset.sum_union hd]
  rfl

theorem exits_log (K : ℝ) (x : Spin (SL.Vertex d R)) (hx : x none = false) :
    logWt p0 q0 K (exits d R) x =
    ∑ i : ↥(phaseCube d R), K * frozenField (phaseCube d R) (fun _ => false) i *
      mag i (x ∘ placeV d (le_refl R)) := by
  rw [logWt,exits,Finset.sum_filter,Fintype.sum_prod_type]
  symm
  refine Fintype.sum_equiv (chart d R) _ _ fun i => ?_
  rw [frozenField,Finset.sdiff_eq_filter,Finset.sum_filter,torusNbr_image (by omega),
      Finset.sum_image (torusMove_inj (by omega) i.val).injOn,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : phaseMove (chart d R i).val k ∈ cube d R
  · simp [h,(ghost_iff _ _).mp h]
  have h' := mt (ghost_iff i k).mpr h
  simp only [h,h',not_false_eq_true,ite_true,q0,dite_eq_right,hx]
  change K * spinSign false * spinSign (x (some (chart d R i))) =
    K * (spinSign (x (some (chart d R i))) * spinSign false)
  ring

theorem minus_energy (K h : ℝ) (x : Spin (SL.Vertex d R)) (hx : x none = false) :
    Minus.energy p0 q0 K h (H d R) x =
    -h + energy K (directed (phaseCube d R)) (bdSiteField K h (phaseCube d R) (fun _ => false))
      (x ∘ placeV d (le_refl R)) := by
  have he : (∑ i, spinSign (x i)) = -1 +
      ∑ i, mag i (x ∘ placeV d (le_refl R)) := by
    rw [Fintype.sum_option,hx]
    change (-1:ℝ) + _ = _
    congr 1
    exact (Equiv.sum_comp (chart d R) (fun i => spinSign (x (some i)))).symm
  rw [Minus.energy,split_log,exits_log K x hx,free_proj d (le_refl R),he,energy]
  simp only [bdSiteField,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem minus_mean (d R : ℕ) {K h : ℝ} (hk : 0 ≤ K) :
    Minus.fixMean (Minus.energy p0 q0 K h (H d R)) none (Minus.obs d R) =
      cubeMean d K h 1 R false := by
  let e := placeV d (le_refl R)
  let w (x : Spin (SL.Vertex d R)) := if x none = false then Real.exp (-h) else 0
  have ht : none ∉ Set.range e := by rintro ⟨_,ha⟩; cases ha
  have hw (x y : Spin (SL.Vertex d R)) (hx : ∀ i, i ∉ Set.range e → x i = y i) :
      w x = w y := by unfold w; rw [hx none ht]
  have hp : 0 < ∑ x, w x := by
    refine Finset.sum_pos' (fun x _ => ?_) ⟨fun _ => false,Finset.mem_univ _,?_⟩
    · unfold w; split
      · exact (Real.exp_pos _).le
      exact le_rfl
    simp [w,Real.exp_pos]
  have ho (x : Spin (SL.Vertex d R)) : Minus.obs d R x =
      mag (phaseOrigin d R) (x ∘ e) := by simp only [Minus.obs,e,mag,Function.comp_apply,place_origin]
  rw [cubeMean,frozen_mean K h _ _ (by omega) hk]
  change _ = mean _ (mag (phaseOrigin d R))
  rw [← weighted_mean (place_injective d (le_refl R)) w hw hp.ne',Minus.fixMean]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x none = false
    · simp only [w,hx,ite_true,minus_energy K h x hx,Real.exp_add,ho,e]
      ring
    simp [w,hx]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x none = false
  · simp only [w,hx,ite_true,minus_energy K h x hx,Real.exp_add]
  simp [w,hx]

end
end IsingStability.Stopped.Susc.Free.Light
