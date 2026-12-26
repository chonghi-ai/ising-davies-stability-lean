import Plus27Mono

/-! # A real critical inverse temperature specified by its greatest lower bound -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open Filter Topology

variable {d : ℕ} {J β βc : ℝ}

/-- Positive spontaneous magnetisation in the plus-box limit, restricted to β ≥ 0. -/
def orderedSet (d : ℕ) (J : ℝ) :=
  {b : ℝ | 0 ≤ b ∧ 0 < slabMStar d J b}

theorem beta_nonneg (hc : IsGLB (orderedSet d J) βc) : 0 ≤ βc :=
  hc.2 (show (0:ℝ) ∈ lowerBounds (orderedSet d J) from fun _ h => h.1)

theorem glb_sInf (ho : (orderedSet d J).Nonempty) :
    IsGLB (orderedSet d J) (sInf (orderedSet d J)) :=
  isGLB_csInf ho ⟨0,fun _ h => h.1⟩

theorem order_above (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc) (h : βc < β) :
    0 < slabMStar d J β := by
  obtain ⟨b,hb,_,ht⟩ := hc.exists_between h
  exact hb.2.trans_le (slabMStar_mono hJ hb.1 ht.le d)

theorem order_below (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc) (hb : 0 ≤ β)
    (h : β < βc) : slabMStar d J β = 0 :=
  le_antisymm (le_of_not_gt fun h' => h.not_ge (hc.1 ⟨hb,h'⟩)) (slabMStar_nonneg hJ hb d)

theorem order_right (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc) :
    ∀ᶠ b in 𝓝[>] βc, 0 < slabMStar d J b :=
  (show ∀ᶠ b in 𝓝[>] βc, βc < b from self_mem_nhdsWithin).mono
    fun _ h => order_above hJ hc h

theorem order_frequent (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc) :
    ∃ᶠ b in 𝓝[>] βc, 0 < slabMStar d J b :=
  (order_right hJ hc).frequently

theorem glb_critical (hJ : 0 ≤ J) (hc : IsGLB (orderedSet d J) βc)
    (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b) : Critical d J βc :=
  critical_of_cut hJ (beta_nonneg hc) (order_frequent hJ hc)
    fun b h => hf b ((beta_nonneg hc).trans h.le)

end Susc.Free.SL
end
end IsingStability.Stopped
