import Sharp29Factor
import Sharp29Parts

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V] [DecidableEq V]

def fiber (H : Finset L) (b : V) (S : Finset V) :=
  H.powerset.filter fun A => zone p q b A = S

variable [DecidableEq L]
theorem conditional (H : Finset L) (K : ℝ) (a b i : V) {S : Finset V}
    (ha : a ∈ S) (hb : b ∉ S) (hi : i ∈ S) :
    ∑ A ∈ fiber p q H b S, link p q a i A * wt p q (act K) A =
      corr p q K (inner p q H S) a i * ∑ A ∈ fiber p q H b S, wt p q (act K) A := by
  let I := inner p q H S
  have hI : I ⊆ H := Finset.filter_subset _ _
  have hn {B : Finset L} (h : B ∈ I.powerset) : ∀ e ∈ B, p e ∈ S ∧ q e ∈ S :=
    fun _ he => (Finset.mem_filter.mp (Finset.mem_powerset.mp h he)).2
  rw [fiber, Finset.sum_filter, Finset.sum_filter, split_subsets hI, split_subsets hI,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hz (B) (h : B ∈ I.powerset) : zone p q b (D ∪ B) = S ↔ zone p q b D = S :=
    zone_union hb (hn h)
  by_cases h : zone p q b D = S
  · have hu := zone_outside h (Finset.mem_powerset.mp hD)
    let c := wt p q (act K) D / cnt p q ∅
    calc
      _ = c * ∑ B ∈ I.powerset, link p q a i B * wt p q (act K) B := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [ite_eq_left ((hz B hB).mpr h),wt_union _ hu (hn hB),link_union hu (hn hB) ha hi]
        exact mul_left_comm _ _ _
      _ = _ := by
        rw [link_eq, mul_left_comm]
        congr 1
        unfold mass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [ite_eq_left ((hz B hB).mpr h),wt_union _ hu (hn hB)]
  rw [Finset.sum_eq_zero (fun B hB => ite_eq_right (mt (hz B hB).mp h)),
    Finset.sum_eq_zero (fun B hB => ite_eq_right (mt (hz B hB).mp h)),mul_zero]

end
end IsingStability.Stopped.Susc.Free.SL.FK
