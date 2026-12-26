import Minus31Count
import Minus31Pack
import Minus31Price
import Minus31Square

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {d N R : ℕ}

abbrev Config (d R : ℕ) := State (Vertex d R) (Label d R)
def all (d R : ℕ) : Finset (Config d R) := admissible p0 q0 none (H d R)

def bad (d R s : ℕ) : Finset (Config d R) :=
  (all d R).filter fun z => (block z.2 s).Nonempty

def group (d R N t n : ℕ) : Finset (Config d R) :=
  (all d R).filter fun z => N^2 ≤ n ∧ (block z.2 t).card = n ∧
    (cut p0 q0 (block z.2 t) z.2).card ≤ 2*d*n/N

def choices (d R : ℕ) := Finset.range (R+1) ×ˢ Finset.range (Fintype.card (Vertex d R)+1)

theorem select (hn : 0 < N) (he : R = 4*N^2) (hv : Fintype.card (Vertex d R) < 2^N)
    {z : Config d R} (hz : z ∈ bad d R (2*N^2)) :
    ∃ i ∈ choices d R, z ∈ group d R N i.1 i.2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hz
  have hm : N^2 ≤ (block z.2 (3*N^2)).card := by
    rw [show 3*N^2 = 2*N^2+N^2 by ring]
    exact reach hb (by omega)
  obtain ⟨t,h1,h2,h3⟩ := square_choice (fun i => (block z.2 i).card) hn
    ((pow_pos hn 2).trans_le hm) ((Finset.card_le_univ _).trans_lt hv)
  let n := (block z.2 t).card
  have hu : n ≤ Fintype.card (Vertex d R) := Finset.card_le_univ _
  refine ⟨(t,n),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
    Finset.mem_range.mpr (Nat.lt_succ_of_le hu)⟩,Finset.mem_filter.mpr ⟨ha,hm.trans
      (Finset.card_le_card (smaller _ h1)),rfl,?_⟩⟩
  have ht := cut_bound ((allowed _ _ _ _ z).mp ha).1 (he.symm ▸ h2 : t < R)
  exact ht.trans ((Nat.le_div_iff_mul_le hn).mpr (by
    rw [Nat.mul_assoc,Nat.mul_comm _ N]
    exact Nat.mul_le_mul_left _ h3))

theorem group_bound {h u : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (hn : 0 < N)
    (hg : 2*(d:ℝ)*Real.log (max 1 u * (Fintype.card (Label d R) + (1:ℝ))) ≤ h*N)
    (t n : ℕ) :
    ∑ z ∈ group d R N t n, weight u h z ≤ Real.exp (-h*N^2) *
       ∑ z ∈ all d R, weight u h z := by
  rcases (group d R N t n).eq_empty_or_nonempty with hem|⟨v,hv⟩
  · rw [hem,Finset.sum_empty]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => weight_nn hu h _)
  let k := 2*d*n/N
  have hk : k * N ≤ 2*d*n := Nat.div_mul_le_self _ _
  have ha := price (Finset.mem_filter.mp hv).2.1 hn hk
    (one_le_mul_of_one_le_of_one_le (le_max_left 1 u) (le_add_of_nonneg_left (Nat.cast_nonneg _))) hh hg
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg fun _ _ => weight_nn hu h _))
  exact packing p0 q0 none (H d R) (ball d R t) (fun h' => (at_ball _).mp h')
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2.2.1)
    (fun _ hz => (Finset.mem_filter.mp hz).2.2.2) hu h

theorem bad_bound {h u : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (hn : 0 < N)
    (he : R = 4*N^2) (hv : Fintype.card (Vertex d R) < 2^N)
    (hg : 2*(d:ℝ)*Real.log (max 1 u * (Fintype.card (Label d R) + (1:ℝ))) ≤ h*N) :
    ∑ z ∈ bad d R (2*N^2), weight u h z ≤
      ((R:ℝ)+1)*(Fintype.card (Vertex d R)+(1:ℝ))*Real.exp (-h*N^2) *
        ∑ z ∈ all d R, weight u h z := by
  apply (cover _ (choices d R) (fun i => group d R N i.1 i.2) (weight u h)
    (weight_nn hu h) (fun _ => select hn he hv) (fun i _ => group_bound hu hh hn hg i.1 i.2)).trans_eq
  rw [choices,Finset.card_product,Finset.card_range,Finset.card_range]
  push_cast
  ring

end
end IsingStability.Stopped.Susc.Free.SL.Minus

