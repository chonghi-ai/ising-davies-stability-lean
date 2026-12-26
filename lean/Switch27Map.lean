import Switch27Exit

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open scoped symmDiff
variable {V L : Type} [DecidableEq L] {p q : L → V} {H E T A B : Finset L}
  {a b : V} {S : V → Prop} {t : ℝ} {e : L}

open Classical in
/-- Its inputs deliberately omit the original colours. -/
def route (p q : L → V) (D : Finset L) (a u : V) : Finset L :=
  if h : Joined p q D a u then Classical.choose (Classical.choose_spec h) else ∅

theorem route_spec {D : Finset L} {u : V} (h : Joined p q D a u) :
    ∃ U, Walk p q D a u U (route p q D a u) := by
  unfold route
  rw [dite_eq_left h]
  exact ⟨_,Classical.choose_spec (Classical.choose_spec h)⟩

theorem exit_route (h : Exit p q E T a A B e) :
    let P := route p q (singles E A B) a (p e)
    P ⊆ A ∆ B ∧ P ⊆ E ∧ e ∉ P ∧ Sources p q P a (p e) := by
  obtain ⟨_,hw⟩ := route_spec h.2.2.2
  obtain ⟨hs,hc⟩ := walk_parity hw
  exact ⟨fun _ hi => (Finset.mem_inter.mp (hs hi)).1,
    fun _ hi => (Finset.mem_inter.mp (hs hi)).2,
    fun hi => h.2.2.1 (Finset.mem_inter.mp (hs hi)).2,hc⟩

def switchPair (p q : L → V) (E : Finset L) (a : V) (e : L) (A B : Finset L) :
    Finset L × Finset L :=
  let P := route p q (singles E A B) a (p e)
  ((A ∆ P).erase e,B ∆ P)

def recoverPair (p q : L → V) (E : Finset L) (a : V) (e : L) (Y : Finset L × Finset L) :
    Finset L × Finset L :=
  let P := route p q (singles E Y.1 Y.2) a (p e)
  (insert e Y.1 ∆ P,Y.2 ∆ P)

theorem switch_recover (h : Exit p q E T a A B e) :
    recoverPair p q E a e (switchPair p q E a e A B) = (A,B) := by
  simp only [recoverPair,switchPair,singles_change h.2.2.1,
    change_restore h.2.1 (exit_route h).2.2.1,symmDiff_symmDiff_cancel_right]

theorem switch_weight (h : Exit p q E T a A B e) (t : ℝ) :
    let Y := switchPair p q E a e A B
    t ^ A.card * t ^ B.card = t * (t ^ Y.1.card * t ^ Y.2.card) :=
  change_weight t h.2.1 (exit_route h).2.2.1 (exit_route h).1

theorem switch_mem (he : E ⊆ H) (h : Exit p q E T a A B e)
    (hA : A ∈ sector p q H a b) (hB : B ∈ sector p q E a a) :
    switchPair p q E a e A B ∈ sector p q H (q e) b ×ˢ sector p q E a (p e) := by
  classical
  obtain ⟨_,hp,hf,hs⟩ := exit_route h
  obtain ⟨hA,sa⟩ := Finset.mem_filter.mp hA
  obtain ⟨hB,sb⟩ := Finset.mem_filter.mp hB
  have au := Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.Subset.trans hp he)
  have bu := Finset.union_subset (Finset.mem_powerset.mp hB) hp
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans
      (Finset.erase_subset _ _) (Finset.Subset.trans Finset.symmDiff_subset_union au)),
      char_change h.2.1 hf sa hs⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans
    Finset.symmDiff_subset_union bu),char_change_other sb hs⟩

end Susc.Free.SL
end
end IsingStability.Stopped
