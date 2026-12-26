import MSWPositive

/-! # The smallest positive eigenvalue of the periodic forward operator -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def mswSpectralGap (d L : ℕ) (K : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ (mswNegForward d L K).HasEigenvalue r}

theorem msw_gap_least (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ) :
    IsLeast {r : ℝ | 0 < r ∧ (mswNegForward d L (β*J)).HasEigenvalue r}
      (mswSpectralGap d L (β*J)) := by
  classical
  let A := mswNegForward d L (β*J)
  let s := {r : ℝ | 0 < r ∧ A.HasEigenvalue r}
  have hfin : s.Finite := (Module.End.finite_hasEigenvalue A).subset fun _ h => h.2
  obtain ⟨r,hp,hr⟩ := msw_positive_eigen J β d hl
  have hn : hfin.toFinset.Nonempty := ⟨r,hfin.mem_toFinset.mpr ⟨hp,hr⟩⟩
  have hmin : IsLeast s (hfin.toFinset.min' hn) :=
    ⟨hfin.mem_toFinset.mp (Finset.min'_mem _ _),
      fun x hx => Finset.min'_le _ _ (hfin.mem_toFinset.mpr hx)⟩
  change IsLeast s (sInf s)
  rw [hmin.csInf_eq]
  exact hmin

theorem msw_eigen_to_heat {d L : ℕ} (hl : 3 ≤ L) (J β r : ℝ)
    (hr : (mswNegForward d L (β*J)).HasEigenvalue r) :
    ∃ f : Spin (TorusSite d L) → ℝ, f ≠ 0 ∧ heatQ (torusProb J 0 β) f = (-r) • f := by
  obtain ⟨w,hw⟩ := hr.exists_hasEigenvector
  obtain ⟨he,hn⟩ := Module.End.hasEigenvector_iff.mp hw
  have he' := Module.End.mem_eigenspace_iff.mp he
  let f := fun x => w x / gibbsProb J 0 β x
  have hwf : (fun x => gibbsProb J 0 β x * f x) = w := by
    funext x
    exact mul_div_cancel₀ (w x) (gibbsProb_pos _ _ _ _).ne'
  refine ⟨f,?_,?_⟩
  · intro hf
    apply hn
    rw [← hwf,hf]
    funext x
    exact mul_zero _
  · funext x
    have hq := msw_conjugate hl J β f x
    rw [hwf,he',Pi.smul_apply,smul_eq_mul,← congrFun hwf x] at hq
    apply mul_left_cancel₀ (gibbsProb_pos J 0 β x).ne'
    rw [Pi.smul_apply,smul_eq_mul]
    linarith only [hq]

theorem msw_gap_eigen (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ) :
    0 < mswSpectralGap d L (β*J) ∧ ∃ f : Spin (TorusSite d L) → ℝ, f ≠ 0 ∧
      heatQ (torusProb J 0 β) f = (-mswSpectralGap d L (β*J)) • f :=
  let he := (msw_gap_least d hl J β).1
  ⟨he.1, msw_eigen_to_heat hl J β _ he.2⟩

end
end IsingStability.Stopped

