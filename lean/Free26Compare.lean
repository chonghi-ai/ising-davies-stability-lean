import Free26Cube

/-! # All sufficiently large periodic boxes dominate the free limit on any prescribed finite observation -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

open Filter Topology
variable {d : ℕ} {J β : ℝ}

theorem compare_all (hK : 0 ≤ β*J) (B : Finset (PhaseSite d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, B ⊆ cube d r ∧ ∀ L : ℕ, ∀ hl : 3 ≤ L, 2*r+1 ≤ L →
      Set.InjOn (place (d := d) r hl) B ∧
      ∀ x ∈ B, ∀ y ∈ B, G (β*J) (y-x) ≤ corr J β (place r hl x) (place r hl y) + δ := by
  have hxy (x y : ↥B) : ∀ᶠ r in atTop, G (β*J) (y.val-x.val) - δ <
      finiteCorr (β*J) (cube d r) x.val y.val :=
    (cube_tendsto hK x.val y.val).eventually (eventually_gt_nhds (sub_lt_self _ hδ))
  obtain ⟨r,hr,h⟩ := (((cubes_exhaust d).eventually (eventually_ge_atTop B)).and
    (Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun y => hxy x y)).exists
  refine ⟨r,hr,fun _ hl hf => ⟨(place_inj d hl hf).mono hr,?_⟩⟩
  intro x hx y hy
  exact sub_le_iff_le_add.mp ((h ⟨x,hx⟩ ⟨y,hy⟩).le.trans (cube_periodic hK hl hf x y))

theorem dominates (hK : 0 ≤ β*J) (d : ℕ) : Dominates d J β (G (β*J)) := by
  intro B δ hδ
  obtain ⟨r,_,h⟩ := compare_all hK B hδ
  have hl : 3 ≤ 2*r+3 := by omega
  exact ⟨_,hl,place r hl,h _ hl (by omega)⟩

theorem nonsummable_static (hK : 0 ≤ β*J) (hu : ¬Summable (G (d := d) (β*J))) :
    StaticInput d J β :=
  ⟨G (β*J),limit_nonneg hK,hu,dominates hK d⟩

theorem order_static (hd : 0 < d) (hK : 0 ≤ β*J) {m : ℝ} (hm : 0 < m)
    (ho : ∀ z : PhaseSite d, m^2 ≤ G (β*J) z) : StaticInput d J β :=
  lattice_from_order hd _ (dominates hK d) hm ho

theorem nonsummable_gap (hK : 0 ≤ β*J) (hu : ¬Summable (G (d := d) (β*J))) :
    ArbitrarilySmallGap d (β*J) :=
  static_gap (nonsummable_static hK hu)

end Susc.Free
end
end IsingStability.Stopped
