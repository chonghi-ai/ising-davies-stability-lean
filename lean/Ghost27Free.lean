import Ghost27Half

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

def incl (d : ℕ) (hr : r ≤ N) (i : ↥(cube d r)) : Vertex d N :=
  some ⟨i.val,cube_sub d hr i.property⟩

theorem incl_inj (d : ℕ) (hr : r ≤ N) : Function.Injective (incl d hr) := by
  intro i j h
  unfold incl at h
  have hh := Option.some.inj h
  have ht := congrArg Subtype.val hh
  exact Subtype.ext ht

def linkPair (e : Label d N) (he : e ∈ directed d N r) : ↥(cube d r) × ↥(cube d r) :=
  (⟨_,((directed_mem e).mp he).1⟩,⟨_,((directed_mem e).mp he).2⟩)

theorem directed_field (hr : r ≤ N) (K : ℝ) (x : Spin (Vertex d N)) :
    logWt p0 q0 (K/2) (directed d N r) x =
      field K (bonds (cube d r)) (x ∘ incl d hr) := by
  rw [logWt,field]
  refine Finset.sum_bij linkPair ?_ ?_ ?_ ?_
  · intro e he
    exact (bonds_mem _ _ _).mpr ⟨e.2,rfl⟩
  · rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
    have hij : i = j := Subtype.ext (congrArg (fun p => p.1.val) he)
    subst j
    exact Prod.ext rfl (step_unique i.val (congrArg (fun p => p.2.val) he))
  · rintro ⟨i,j⟩ hij
    obtain ⟨k,hk⟩ := (bonds_mem _ _ _).mp hij
    let e : Label d N := (⟨i.val,cube_sub d hr i.property⟩,k)
    have he : e ∈ directed d N r :=
      (directed_mem _).mpr ⟨i.property,hk.symm ▸ j.property⟩
    exact ⟨e,he,Prod.ext rfl (Subtype.ext hk)⟩
  · intro e he
    rw [q0,dite_eq_left (cube_sub d hr ((directed_mem e).mp he).2)]
    rfl

theorem ghost_free (K : ℝ) (hr : r ≤ N) (i j : ↥(cube d N))
    (hi : i.val ∈ cube d r) (hj : j.val ∈ cube d r) :
    corr p0 q0 K (E d N r) (some i) (some j) = finiteCorr K (cube d r) i.val j.val := by
  let B := bonds (cube d r)
  let e := incl d hr
  have hw (x : Spin (Vertex d N)) : logWt p0 q0 K (E d N r) x =
      field K (B.image (Prod.map e e)) x := by
    rw [half_directed hr,directed_field hr]
    change _ = ∑ p ∈ B.image (Prod.map e e), K/2 * (spinSign (x p.1) * spinSign (x p.2))
    rw [Finset.sum_image ((incl_inj d hr).prodMap (incl_inj d hr)).injOn]
    rfl
  rw [finiteCorr_mem K hi hj,← pair_image K B _ _ (incl_inj d hr)]
  simp only [corr,hw]
  rfl

end Susc.Free.SL
end
end IsingStability.Stopped
