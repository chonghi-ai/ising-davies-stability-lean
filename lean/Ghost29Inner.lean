import Ghost29Shape

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

namespace Susc.Free.SL

variable {d N : ℕ}

variable (S : Finset (Vertex d N))

def shapeIncl (i : ↥(ghostShape S)) : Vertex d N :=
  some ⟨i.val,ghostShape_sub S i.property⟩

theorem shapeIncl_inj : Function.Injective (shapeIncl S) := by
  intro i j h
  unfold shapeIncl at h
  have he := congrArg Subtype.val (Option.some.inj h)
  exact Subtype.ext he

def shapePair (e : Label d N) (he : e ∈ shapeDirs S) :
    ↥(ghostShape S) × ↥(ghostShape S) :=
  (⟨_,((shapeDirs_mem S e).mp he).1⟩,⟨_,((shapeDirs_mem S e).mp he).2⟩)

theorem shape_field (K : ℝ) (x : Spin (Vertex d N)) :
    logWt p0 q0 (K/2) (shapeDirs S) x =
      field K (bonds (ghostShape S)) (x ∘ shapeIncl S) := by
  rw [logWt,field]
  refine Finset.sum_bij (shapePair S) ?_ ?_ ?_ ?_
  · intro e he
    exact (bonds_mem _ _ _).mpr ⟨e.2,rfl⟩
  · rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
    have hij : i = j := Subtype.ext (congrArg (fun p => p.1.val) he)
    subst j
    exact Prod.ext rfl (step_unique i.val (congrArg (fun p => p.2.val) he))
  · rintro ⟨i,j⟩ hij
    obtain ⟨k,hk⟩ := (bonds_mem _ _ _).mp hij
    let e : Label d N := (⟨i.val,ghostShape_sub S i.property⟩,k)
    have he : e ∈ shapeDirs S :=
      (shapeDirs_mem S _).mpr ⟨i.property,hk.symm ▸ j.property⟩
    exact ⟨e,he,Prod.ext rfl (Subtype.ext hk)⟩
  · intro e he
    rw [q0,dite_eq_left (ghostShape_sub S ((shapeDirs_mem S e).mp he).2)]
    rfl

theorem ghost_inner_free (hn : none ∉ S) (K : ℝ) {i j : ↥(cube d N)}
    (hi : some i ∈ S) (hj : some j ∈ S) :
    corr p0 q0 K (FK.inner p0 q0 (H d N) S) (some i) (some j) =
      finiteCorr K (ghostShape S) i.val j.val := by
  let B := bonds (ghostShape S)
  let e := shapeIncl S
  have hw (x : Spin (Vertex d N)) : logWt p0 q0 K (FK.inner p0 q0 (H d N) S) x =
      field K (B.image (Prod.map e e)) x := by
    rw [shape_half hn,shape_field]
    change _ = ∑ p ∈ B.image (Prod.map e e), K/2 * (spinSign (x p.1) * spinSign (x p.2))
    rw [Finset.sum_image ((shapeIncl_inj S).prodMap (shapeIncl_inj S)).injOn]
    rfl
  rw [finiteCorr_mem K ((ghostShape_mem S _).mpr hi) ((ghostShape_mem S _).mpr hj),
    ← pair_image K B _ _ (shapeIncl_inj S)]
  simp only [corr,hw]
  rfl

end Susc.Free.SL

end
end IsingStability.Stopped
