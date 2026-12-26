import SlabDelay
import ThinTime
import SlabGeoBoxLaw

/-! # Regional lower bounds and the longer observation time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {n N : ℕ} (d : ℕ) (J β κ : ℝ) (hd : 0 < d)
    (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

include hd hJ hb hk

theorem slab_all_times (hN : 2*n+5 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    2 * frozenWorst J (2*J) β (slabArea d N n) t ≤
      regionD J (2*J) β κ (slabArea d N n) t ∧
    2 * slabMStar d J β - 2 * slabError d n t ≤
      2 * frozenWorst J (2*J) β (slabArea d N n) t :=
  ⟨(regionD_bounds J (2*J) β κ _ (by omega) hJ hb hk t ht).1,
    slab_classical d J β hN hd hJ.le hb t ht⟩

theorem slab_window (hN : 2*n+5 ≤ N) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ slabDelay d n) :
    2 * slabMStar d J β - (1/2:ℝ)^n / (↑(2*d) : ℝ) ≤
      regionD J (2*J) β κ (slabArea d N n) t := by
  obtain ⟨h1,h2⟩ := slab_all_times d J β κ hd hJ hb hk hN t ht
  exact (sub_le_sub_left (slabError_small d n hd t ht hu) _).trans (h2.trans h1)

theorem slab_paper (hN : 2*n+5 ≤ N) :
    2 * frozenWorst J (2*J) β (slabArea d N n) (thinTime d n) ≤
      regionD J (2*J) β κ (slabArea d N n) (thinTime d n) ∧
    2 * slabMStar d J β - (1/2:ℝ)^n ≤
      2 * frozenWorst J (2*J) β (slabArea d N n) (thinTime d n) := by
  obtain ⟨h1,h2⟩ := slab_all_times d J β κ hd hJ hb hk hN _ (thinTime_pos d n).le
  exact ⟨h1,(sub_le_sub_left (slabError_paper d n hd) _).trans h2⟩

theorem slab_hit_long (hm : 0 < slabMStar d J β) (hN : 2*n+5 ≤ N)
    (herr : (1/2:ℝ)^n / (↑(2*d) : ℝ) ≤ slabMStar d J β)
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    let k := ⌊Real.log (slabMStar d J β) / Real.log ε⌋₊ + 1
    IsLeast {k : ℕ | 0 < k ∧ ε^k < slabMStar d J β} k ∧
    slabDelay d n / k < closedHit (regionD J (2*J) β κ (slabArea d N n)) ε := by
  have ht := (thinTime_pos d n).trans (slabDelay_longer d n hd)
  have hlow := slab_window d J β κ hd hJ hb hk hN _ ht.le le_rfl
  obtain ⟨k,hk',hkT⟩ := thin_region_time J (2*J) β κ (slabArea d N n)
    (by omega) hJ hb hk _ ε _ hm he he1 ht.le (by linarith only [hlow,herr])
  have hm' := thin_least_log _ _ hm (slabMStar_le_one d J β) he he1
  rw [hk'.unique hm'] at hkT
  exact ⟨hm',hkT⟩

end
end IsingStability.Stopped

