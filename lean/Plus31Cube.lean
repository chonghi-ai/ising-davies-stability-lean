import Plus31Bridge

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {d r : ℕ}

theorem cube_lip (j : Fin d) (e : ↥(phaseCube d r) × ↥(phaseCube d r))
    (he : e ∈ directed (phaseCube d r)) :
    let f := fun x : ↥(phaseCube d r) => (phaseEmbed x.val j).natAbs
    f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1 := by
  have h := (Finset.mem_filter.mp he).2
  rw [torusNbr_image (by omega : 3 ≤ 2*r+3)] at h
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
  have hc := phaseEmbed_move e.1 k
  rw [hk] at hc
  have hv := phaseMove_range (phaseEmbed e.1.val) k j
  rw [← hc] at hv
  rw [abs_lt] at hv
  dsimp only
  omega

theorem shell_level (b : ↥(phaseCube d r)) (hb : b ∈ shell d r) :
    ∃ f : ↥(phaseCube d r) → ℕ, f (phaseOrigin d r) = 0 ∧ f b = r ∧
      ∀ e ∈ directed (phaseCube d r), f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1 := by
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨hn,hx'⟩ := Finset.mem_sdiff.mp hx
  rw [phaseCube_mem] at hx'
  push Not at hx'
  obtain ⟨j,hj⟩ := hx'
  rw [torusNbr_image (by omega : 3 ≤ 2*r+3)] at hn
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hn
  refine ⟨fun i => (phaseEmbed i.val j).natAbs,by simp [phaseEmbed_center],?_,cube_lip j⟩
  have hm := (phaseCube_mem _).mp b.property j
  have hv := phaseMove_range (phaseEmbed b.val) k j
  rw [← phaseEmbed_move] at hv
  rw [abs_lt] at hv
  dsimp only
  unfold phaseEmbed at hv ⊢
  omega

theorem plus_free (d r : ℕ) {J H : ℝ} (hJ : 0 ≤ J) (hH : 0 ≤ H) :
    cubeMean d J H 1 r true - free d r J H ≤ (shell d r).card * rate H r := by
  rw [cubeMean,frozen_mean J H _ _ (by omega) hJ,extfield]
  exact gains hJ hH (fun _ => le_rfl) (phaseOrigin d r) (shell d r) r shell_level (lift_nn hJ)

end
end IsingStability.Stopped.Susc.Free.Light
