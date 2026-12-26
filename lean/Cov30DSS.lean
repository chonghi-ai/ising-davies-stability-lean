import Cov30Pin

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

variable (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0)
include hs hd
theorem step {h : V → ℝ} {i : V} (hi : i ∈ S) (hn : 0 ≤ h i)
    (hb : Compare J S (Function.update h i 0))
    (hc : Compare J (S.erase i) (J i))
    (hp : Compare J (S.erase i) (Function.update h i 0 + J i)) :
    Compare J S h := by
  intro f o ho
  rw [mag_add J S f hs hd hi,mag_add J S (-f) hs hd hi,mag_remove J S hs hd hi o h]
  exact pair_step J S _ (Real.one_le_exp_iff.mpr (by linarith))
    (cond_inc J S _ ho hc) (cond_inc J S _ ho hc)
    (fun H hH => (shift_compare J S f hs hd hi hb hi H hH).2)
    (shift_compare J S f hs hd hi hb ho)
    (cond_compare J S f ho hp).2

variable (hJ : ∀ i j, 0 ≤ J i j)
include hJ

theorem compare_on (T : Finset V) (h : V → ℝ) (hn : ∀ i ∈ S, 0 ≤ h i)
    (ht : ∀ i ∈ S, i ∉ T → h i = 0) : Compare J S h := by
  induction S using Finset.strongInductionOn generalizing T h with
  | _ S ih =>
    induction T using Finset.strongInductionOn generalizing h with
    | _ T ihT =>
      by_cases he : ∀ i ∈ S, h i = 0
      · exact compare_empty J S h he
      push Not at he
      obtain ⟨i,hi,hh⟩ := he
      have hit : i ∈ T := by_contra (fun e => hh (ht i hi e))
      have h0 (j : V) (hj : j ∈ S) : 0 ≤ Function.update h i 0 j := by
        by_cases hji : j = i
        · simp [hji]
        rw [Function.update_of_ne hji]
        exact hn j hj
      refine step J S hs hd hi (hn i hi)
        (ihT (T.erase i) (Finset.erase_ssubset hit) _ h0 ?_)
        (ih _ (Finset.erase_ssubset hi) S _ (fun j _ => hJ i j)
          (fun j hj he => (he (Finset.mem_erase.mp hj).2).elim))
        (ih _ (Finset.erase_ssubset hi) S _
          (fun j hj => add_nonneg (h0 j (Finset.mem_erase.mp hj).2) (hJ i j))
          (fun j hj he => (he (Finset.mem_erase.mp hj).2).elim))
      intro j hj he
      by_cases hji : j = i
      · simp [hji]
      rw [Function.update_of_ne hji]
      exact ht j hj (fun ht' => he (Finset.mem_erase.mpr ⟨hji,ht'⟩))

theorem dss (h : V → ℝ) (hn : ∀ i ∈ S, 0 ≤ h i) : Compare J S h :=
  compare_on J S hs hd hJ S h hn (fun _ hi he => (he hi).elim)

end
end IsingStability.Stopped.DSS
