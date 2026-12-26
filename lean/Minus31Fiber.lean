import Minus31Mass

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable (p q : L → V) (b : V) (E : Finset L)

variable {K h : ℝ}

theorem compare_fiber (hK : 0 ≤ K) (hh : 0 ≤ h)
    (o : V) (F : Finset L) (S : Finset V) (P : Finset L → Prop)
    (hc : ∀ A ∈ FK.fiber p q E b S, ¬ P A → o ∈ S ∧ F ⊆ FK.inner p q E S) :
    mean (energy p q K h F) (fun x => spinSign (x o)) *
      (∑ A ∈ FK.fiber p q E b S, part p q b K h (fun _ => 1) A) -
      (∑ A ∈ FK.fiber p q E b S, part p q b K h (fun x => spinSign (x o)) A) ≤
    2 * ∑ A ∈ FK.fiber p q E b S, if P A then part p q b K h (fun _ => 1) A else 0 := by
  by_cases hg : ∃ A ∈ FK.fiber p q E b S, ¬ P A
  · obtain ⟨A,ha,hp⟩ := hg
    obtain ⟨ho,hs⟩ := hc A ha hp
    have hb := FK.zone_ex (Finset.mem_filter.mp ha).2
    rw [conditional p q b E K h o ho hb]
    have hm := mono p q _ hK hh hs (sign_at o)
    apply le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hm
      (Finset.sum_nonneg fun _ _ => atom_nn p q b hK h _)))
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun A _ => by
      split
      · exact atom_nn p q b hK h A
      exact le_rfl)
  push Not at hg
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun A ha => ?_
  rw [ite_eq_left (hg _ ha)]
  have hu := mul_le_of_le_one_left (atom_nn p q b hK h A)
    (mean_top (energy p q K h F) o)
  linarith only [hu,atom_low p q b hK h A o]

theorem compare (hK : 0 ≤ K) (hh : 0 ≤ h)
    (o : V) (F : Finset L) (P : Finset L → Prop)
    (hc : ∀ A ⊆ E, ¬ P A → o ∈ FK.zone p q b A ∧ F ⊆ FK.inner p q E (FK.zone p q b A))
    {r : ℝ} (hr : ∑ z ∈ (admissible p q b E).filter (fun z => P z.2), weight (FK.act K) h z ≤
      r * ∑ z ∈ admissible p q b E, weight (FK.act K) h z) :
    mean (energy p q K h F) (fun x => spinSign (x o)) -
      fixMean (energy p q K h E) b (fun x => spinSign (x o)) ≤ 2*r := by
  have hp := mass_pos p q b E hK h
  rw [by_ratio,sub_div' hp.ne',div_le_iff₀ hp,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
  have he := decomp p q b E K h (fun _ => 1) P
  have hu := total p q b E K h (fun _ => 1)
  simp only [one_mul] at he hu
  rw [he,hu,total p q b E K h (fun x => spinSign (x o)),Finset.sum_filter,← FK.fiber_sum p q E b,← FK.fiber_sum p q E b,
    ← FK.fiber_sum p q E b,Finset.mul_sum,← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => compare_fiber p q b E hK hh o F S P ?_
  intro A ha hA
  obtain ⟨ha',rfl⟩ := Finset.mem_filter.mp ha
  exact hc A (Finset.mem_powerset.mp ha') hA

end
end IsingStability.Stopped.Susc.Free.SL.Minus

