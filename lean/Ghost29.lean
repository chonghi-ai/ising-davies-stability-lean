import Ghost29Inner
import Ghost29Exits

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL

variable {d N : ℕ}

variable {K : ℝ} {i : ↥(cube d N)} {S : Finset (Vertex d N)}

open Classical in
theorem ghost_cost (hi : i.val = 0) (hs : some i ∈ S) (hn : none ∉ S) :
    FK.cost p0 q0 K (H d N) (some i) S =
      ∑ z ∈ ghostShape S, ∑ k : Fin d × Bool, if phaseMove z k ∈ ghostShape S then 0
        else finiteCorr K (ghostShape S) 0 z := by
  let f := fun u v => if FK.out S u v then corr p0 q0 K (FK.inner p0 q0 (H d N) S)
      (some i) u else 0
  have hf (v) : f none v = 0 := by simp [f,FK.out,hn]
  rw [show FK.cost p0 q0 K (H d N) (some i) S = _ from ghost_orient f hf, Fintype.sum_prod_type]
  change _ = ∑ z ∈ (Finset.univ.filter (fun j : ↥(cube d N) => some j ∈ S)).image Subtype.val,
    ∑ k : Fin d × Bool, if phaseMove z k ∈ ghostShape S then 0 else finiteCorr K (ghostShape S) 0 z
  rw [Finset.sum_image Subtype.val_injective.injOn,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : some j ∈ S
  · rw [ite_eq_left hj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq : phaseMove j.val k ∈ ghostShape S ↔ q0 (j,k) ∈ S := ghostShape_tip hn (j,k)
    simp only [f,FK.out,p0,hj,true_and,ghost_inner_free S hn K hs hj,hi,hq]
    split_ifs <;> tauto
  · simp [f,FK.out,p0,hj]

theorem ghost_phi_eq (hi : i.val = 0) (hs : some i ∈ S) (hn : none ∉ S) :
    phi (ghostShape S) K = Real.tanh K * FK.cost p0 q0 K (H d N) (some i) S := by
  rw [phi,ghost_cost hi hs hn]

theorem ghost_to_phi (hK : 0 ≤ K) (hi : i.val = 0) (hs : some i ∈ S) (hn : none ∉ S)
    (hc : FK.cost p0 q0 K (H d N) (some i) S < 1) :
    ∃ A : Finset (PhaseSite d), 0 ∈ A ∧ phi A K < 1 := by
  refine ⟨ghostShape S,hi ▸ ((ghostShape_mem S i).mpr hs),?_⟩
  rw [ghost_phi_eq hi hs hn]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc.le (tanh_bounds hK).1)
  rw [mul_one]
  exact Real.tanh_lt_one _

theorem ghost_low_phi (hK : 0 ≤ K) (hi : i.val = 0)
    (h : ¬FK.sep p0 q0 K (H d N) (some i) none) :
    ∃ A : Finset (PhaseSite d), 0 ∈ A ∧ phi A K < 1 := by
  obtain ⟨_,hs,hn,hc⟩ := FK.no_low p0 q0 h
  exact ghost_to_phi hK hi hs hn hc

end Susc.Free.SL

end
end IsingStability.Stopped
