import PhaseStatic

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

variable {d r L : ℕ} (hl : 2*r+3 ≤ L)

def liftSite (d : ℕ) : PhaseBox d r ↪ TorusSite d L where
  toFun x := fun j => Fin.castLE hl (x j)
  inj' := by
    intro x y e
    exact funext fun j => Fin.ext (congrArg (fun z : Fin L => z.val) (congrFun e j))

def area (d : ℕ) := (phaseCube d r).map (liftSite hl d)

def centreMap (d : ℕ) : ↥(phaseCube d r) ≃ ↥(area hl d) where
  toFun i := ⟨liftSite hl d i.val,Finset.mem_map.mpr ⟨_,i.property,rfl⟩⟩
  invFun j := ⟨(Finset.mem_map.mp j.property).choose,(Finset.mem_map.mp j.property).choose_spec.1⟩
  left_inv i := by
    apply Subtype.ext
    apply (liftSite hl d).injective
    exact (Finset.mem_map.mp (show liftSite hl d i.val ∈ area hl d from
      Finset.mem_map.mpr ⟨_,i.property,rfl⟩)).choose_spec.2
  right_inv j := Subtype.ext (Finset.mem_map.mp j.property).choose_spec.2

theorem point (z : PhaseBox d r) : liftSite hl d z ∈ area hl d ↔ z ∈ phaseCube d r := by
  simp only [area, Finset.mem_map, (liftSite hl d).injective.eq_iff,exists_eq_right]

theorem move (i : ↥(phaseCube d r)) (k : Fin d × Bool) :
    liftSite hl d (torusMove i.val k) = torusMove (liftSite hl d i.val) k := by
  funext j
  apply Fin.ext
  change ((torusMove i.val k) j).val = _
  by_cases e : j = k.1
  · subst j
    have hh := (phaseCube_mem _).mp i.property k.1
    simp only [torusMove,Function.update_self]
    change (coordMove (i.val k.1) k.2).val = (coordMove (Fin.castLE hl (i.val k.1)) k.2).val
    unfold coordMove
    split_ifs <;> simp only [Fin.val_castLE] at * <;> omega
  simp only [torusMove,Function.update_of_ne e]
  rfl

def pull (x : Spin (TorusSite d L)) : Spin (PhaseBox d r) := fun z => x (liftSite hl d z)

theorem patch (x : Spin (TorusSite d L)) (y : Spin ↥(area hl d)) (z : PhaseBox d r) :
    supportPatch (fun j => j ∈ area hl d) x y (liftSite hl d z) =
    supportPatch (fun j => j ∈ phaseCube d r) (pull hl x) (y ∘ centreMap hl d) z := by
  by_cases hz : z ∈ phaseCube d r
  · rw [supportPatch_pos _ _ _ _ ((point hl z).mpr hz), supportPatch_pos _ _ _ _ hz]
    rfl
  rw [supportPatch_neg _ _ _ _ (mt (point hl z).mp hz), supportPatch_neg _ _ _ _ hz]
  rfl

theorem rule (J h β : ℝ) (x : Spin (TorusSite d L)) (y : Spin ↥(area hl d))
    (i : ↥(phaseCube d r)) :
    frozenProb J h β (area hl d) x (centreMap hl d i) y =
    frozenProb J h β (phaseCube d r) (pull hl x) i (y ∘ centreMap hl d) := by
  unfold frozenProb torusProb graphField
  rw [torusNbr_image (by omega),torusNbr_image (by omega),Finset.sum_image
    (torusMove_inj (by omega) _).injOn,Finset.sum_image (torusMove_inj (by omega) _).injOn]
  congr 3
  refine Finset.sum_congr rfl fun k _ => ?_
  change spinSign (supportPatch _ x y (torusMove (liftSite hl d i.val) k)) = _
  rw [← move hl i k,patch]

end
end IsingStability.Stopped.Good
