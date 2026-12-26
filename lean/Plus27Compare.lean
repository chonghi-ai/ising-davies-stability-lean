import Plus27Translate

/-! # Comparing an off-centre plus expectation with a translated smaller box -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
open Filter Topology

variable {d : ℕ} {J β : ℝ} {n m N M : ℕ}

theorem sitePlus_compare (hN : 2*n+5 ≤ N) (hM : 2*m+5 ≤ M)
    (e : slabBox d n ↪ slabBox d m)
    (hc : ∀ i x y, (∀ j, y (e j) ≤ x j) →
      slabBoxProb J β true (e i) y ≤ slabBoxProb J β true i x)
    (i : slabBox d n) : sitePlus J β (e i) ≤ sitePlus J β i := by
  rw [sitePlus_eq J β hN i,sitePlus_eq J β hM (e i)]
  let a := slabBoxEquiv d hN
  let b := slabBoxEquiv d hM
  let f := a.symm.toEmbedding.trans (e.trans b.toEmbedding)
  let p := frozenProb J (2*J) β (slabCore d N n) (slabSide true)
  let q := frozenProb J (2*J) β (slabCore d M m) (slabSide true)
  have he (j) : f (a j) = b (e j) := by simp [f]
  have ho : ∀ k x y, (∀ j, y (f j) ≤ x j) → q (f k) y ≤ p k x := by
    intro k x y hxy
    obtain ⟨j,rfl⟩ := a.surjective k
    rw [he]
    change frozenProb _ _ _ _ _ (slabBoxEquiv d hM (e j)) y ≤
      frozenProb _ _ _ _ _ (slabBoxEquiv d hN j) x
    rw [slabBoxProb_eq J β hN,slabBoxProb_eq J β hM]
    apply hc
    intro l
    rw [Function.comp_apply,Function.comp_apply]
    exact (congrArg y (he l).symm).le.trans (hxy (a l))
  have hq := thinMean_limit J (2*J) β (slabCore d M m) (slabSide true) (b (e i)) (by omega) true
  have hp := thinMean_limit J (2*J) β (slabCore d N n) (slabSide true) (a i) (by omega) true
  refine le_of_tendsto_of_tendsto hq hp ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hu := thin_heat_order f p q (frozenProb_mem _ _ _ _ _) (frozenProb_mem _ _ _ _ _)
    ho (a i) t ht
  rwa [he] at hu

theorem sitePlus_le (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (v : slabBox d m) (hv : ∀ j, n ≤ (v j).val ∧ (v j).val+n ≤ 2*m) :
    sitePlus J β v ≤ boxPlus d J β n := by
  have he := sitePlus_compare (N := 2*n+5) (M := 2*m+5) le_rfl le_rfl
    (translateBox v hv) (translateBox_prob v hv hJ hb) (slabBoxCentre d n)
  rwa [translateBox_centre,sitePlus_centre] at he

end Susc.Free.SL
end
end IsingStability.Stopped
