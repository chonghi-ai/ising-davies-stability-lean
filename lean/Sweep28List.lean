import Sweep28Projection

/-! # A gap estimate for any order of all the sites -/
set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section
variable {d L : ℕ} (hd : 1 ≤ d) (hl : 3 ≤ L) (J β : ℝ)

theorem sweep_add (l : List (TorusSite d L)) (f g : Obs d L) :
    sweep J β l (f+g) = sweep J β l f + sweep J β l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih => rw [sweep_cons, P_add, ih, sweep_cons, sweep_cons]

theorem sweep_sub (l : List (TorusSite d L)) (f g : Obs d L) :
    sweep J β l (f-g) = sweep J β l f - sweep J β l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih => rw [sweep_cons, P_sub, ih, sweep_cons, sweep_cons]

theorem sweep_smul (l : List (TorusSite d L)) (a : ℝ) (f : Obs d L) :
    sweep J β l (a • f) = a • sweep J β l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => rw [sweep_cons, P_smul, ih, sweep_cons]

theorem complete_reverse {l : List (TorusSite d L)} (hc : Complete l) : Complete l.reverse :=
  ⟨List.nodup_reverse.mpr hc.1, fun i => List.mem_reverse.mpr (hc.2 i)⟩

include hl

theorem sweep_adj (l : List (TorusSite d L)) (f g : Obs d L) :
    ip J β (sweep J β l f) g = ip J β f (sweep J β l.reverse g) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [sweep_cons, ih, P_symm hl, List.reverse_cons, sweep_append, sweep_cons, sweep_nil]

theorem sweep_centered {J β : ℝ} (l : List (TorusSite d L)) {f : Obs d L}
    (hf : Centered J β f) : Centered J β (sweep J β l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (P_centered hl i hf)

/-- During a partial pass the unvisited sites retain an initial residual term.
The vector of losses vanishes off the visited sites. -/
theorem losses {l : List (TorusSite d L)} (hn : l.Nodup) (f : Obs d L) :
    ∃ a : TorusSite d L → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ l → a i = 0) ∧
      (∑ i, a i ^ 2) + len J β (sweep J β l f) ^ 2 = len J β f ^ 2 ∧
      ∀ i, len J β (Q J β i (sweep J β l f)) ≤
        (if i ∈ l then 0 else len J β (Q J β i f)) + ∑ j ∈ torusNbr i, a j := by
  induction l generalizing f with
  | nil => exact ⟨fun _ => 0, by simp [sweep_nil]⟩
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,hz,hs,hr⟩ := ih hn (P J β j f)
    let b := len J β (Q J β j f)
    have hb : 0 ≤ b := len_nonneg _ _ _
    let v (i : TorusSite d L) := if j = i then b else 0
    have hv (i) : 0 ≤ v i := by unfold v; split <;> first | exact hb | exact le_rfl
    refine ⟨fun i => a i + v i, fun i => add_nonneg (ha i) (hv i), ?_, ?_, ?_⟩
    · intro i hi
      have hne : j ≠ i := fun he => hi (List.mem_cons.mpr (.inl he.symm))
      have hi' : i ∉ l := fun he => hi (List.mem_cons.mpr (.inr he))
      simp [hz i hi', v, hne]
    · have hsq (i) : (a i + v i)^2 = a i ^ 2 + if j = i then b ^ 2 else 0 := by
        by_cases he : j = i
        · subst i
          simp [v, hz j hj]
        · simp [v, he]
      simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, sweep_cons]
      rw [add_right_comm, hs, add_comm]
      exact loss hl J β j f
    · intro i
      rw [sweep_cons, Finset.sum_add_distrib]
      refine (hr i).trans ?_
      have he : (∑ k ∈ torusNbr i, v k) = if j ∈ torusNbr i then b else 0 :=
        Finset.sum_ite_eq _ _ (fun _ => b)
      rw [he]
      by_cases hi : i ∈ l
      · have hv' : 0 ≤ if j ∈ torusNbr i then b else 0 := by split <;> first | exact hb | exact le_rfl
        simp only [hi, List.mem_cons, or_true, ↓reduceIte, zero_add]
        exact le_add_of_nonneg_right hv'
      by_cases hij : i = j
      · subst i
        simp [hi, torusNbr_loopless hl j, Q_P_self hl]
      simp only [hi, List.mem_cons, hij, or_false, ↓reduceIte]
      rw [add_comm (∑ k ∈ torusNbr i, a k), ← add_assoc]
      exact add_le_add_left (Q_P_bound hl J β i j f) _

theorem nbr_sum (a : TorusSite d L → ℝ) :
    (∑ i, ∑ j ∈ torusNbr i, a j) = 2 * (d : ℝ) * ∑ j, a j := by
  calc
    _ = ∑ i, ∑ j, if i ∈ torusNbr j then a j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [torusNbr_symm _ i]
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      simp [torusNbr_card hl]

theorem nbr_sq (a : TorusSite d L → ℝ) :
    (∑ i, (∑ j ∈ torusNbr i, a j)^2) ≤ 4 * (d : ℝ)^2 * ∑ j, a j ^ 2 := by
  calc
    _ ≤ ∑ i, 2 * (d : ℝ) * ∑ j ∈ torusNbr i, a j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [torusNbr_card hl] using
        Finset.sum_mul_sq_le_sq_mul_sq (torusNbr i) (fun _ => (1 : ℝ)) a
    _ = _ := by
      rw [← Finset.mul_sum, nbr_sum hl (fun j => a j ^ 2)]
      ring

theorem sweep_energy {l : List (TorusSite d L)} (hc : Complete l) (f : Obs d L) :
    energy J β (sweep J β l f) ≤
      4 * (d : ℝ)^2 * (ip J β f f - ip J β (sweep J β l f) (sweep J β l f)) := by
  obtain ⟨a,_,_,hs,hr⟩ := losses hl J β hc.1 f
  rw [len_sq, len_sq] at hs
  rw [energy_residual hl, ← eq_sub_of_add_eq hs]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (nbr_sq hl a)
  exact pow_le_pow_left₀ (len_nonneg _ _ _) (by simpa [hc.2 i] using hr i) _

theorem rho_pos (d : ℕ) (J β : ℝ) : 0 < rho d L J β := by
  have hp : 0 < mswSpectralGap d L (β*J) := (msw_gap_least d hl J β).1.1
  unfold rho
  positivity

include hd

theorem sweep_contraction {J β : ℝ} {l : List (TorusSite d L)} (hc : Complete l)
    {f : Obs d L} (hf : Centered J β f) :
    ip J β (sweep J β l f) (sweep J β l f) ≤ rho d L J β * ip J β f f := by
  have hp := (poincare hl J β _ (sweep_centered hl l hf)).trans (sweep_energy hl J β hc f)
  rw [← ip_diag] at hp
  have hd' : 0 < 4 * (d : ℝ)^2 := by positivity
  have hg : 0 < mswSpectralGap d L (β*J) := (msw_gap_least d hl J β).1.1
  rw [rho, le_inv_mul_iff₀ (by positivity), add_mul, one_mul, div_mul_eq_mul_div]
  rw [← le_sub_iff_add_le', div_le_iff₀ hd', mul_comm _ (4 * (d : ℝ)^2)]
  exact hp

end
end IsingStability.Stopped.Susc.Rate
