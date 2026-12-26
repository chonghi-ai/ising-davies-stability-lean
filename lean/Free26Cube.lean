import Free26Growth

/-! # A centered free box fits any containing torus, even if the torus adds seam edges -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

open Filter Topology
variable {d r L : ℕ} {J β K : ℝ}

def cube (d r : ℕ) := grid d (2*r+1) (-(r:ℤ))

theorem cube_mem (x : PhaseSite d) :
    x ∈ cube d r ↔ ∀ j, |x j| ≤ (r:ℤ) := by
  rw [cube,grid_mem]
  simp only [abs_le]
  exact forall_congr' fun _ => by omega

theorem cubes_exhaust (d : ℕ) : Tendsto (cube d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  let r (x : PhaseSite d) := Finset.univ.sup (fun j => (x j).natAbs)
  refine (eventually_ge_atTop (A.sup r)).mono ?_
  intro n hn x hx
  apply (cube_mem x).mpr
  intro j
  have hk : (x j).natAbs ≤ n :=
    (Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ j)).trans
      ((Finset.le_sup (f := r) hx).trans hn)
  rw [abs_le]
  omega

theorem in_cubes (x : PhaseSite d) : ∀ᶠ r in atTop, x ∈ cube d r :=
  ((cubes_exhaust d).eventually (eventually_ge_atTop ({x} : Finset (PhaseSite d)))).mono
    fun _ h => h (Finset.mem_singleton_self x)

theorem cube_tendsto (hK : 0 ≤ K) (x y : PhaseSite d) :
    Tendsto (fun r => finiteCorr K (cube d r) x y) atTop (𝓝 (G K (y-x))) :=
  (free_tendsto hK x y).comp (cubes_exhaust d)

/-- Outside the cube the default value is immaterial. -/
def place (r : ℕ) (hl : 3 ≤ L) (x : PhaseSite d) : TorusSite d L :=
  fun j => if h : (x j + r).toNat < L then ⟨_,h⟩ else ⟨0,by omega⟩

theorem place_val (hl : 3 ≤ L) (hr : 2*r+1 ≤ L)
    {x : PhaseSite d} (hx : x ∈ cube d r) (j : Fin d) :
    ((place r hl x j).val : ℤ) = x j + r := by
  have hb := abs_le.mp ((cube_mem x).mp hx j)
  rw [place,dite_eq_left (show (x j + r).toNat < L by omega)]
  dsimp only
  omega

theorem place_inj (d : ℕ) (hl : 3 ≤ L) (hr : 2*r+1 ≤ L) :
    Set.InjOn (place (d := d) r hl) ↑(cube d r) := by
  intro x hx y hy he
  funext j
  have ha := place_val hl hr hx j
  have hb := place_val hl hr hy j
  rw [he] at ha
  omega

theorem place_adj (hl : 3 ≤ L) (hr : 2*r+1 ≤ L) (x : PhaseSite d) (hx : x ∈ cube d r)
    (y : PhaseSite d) (hy : y ∈ cube d r) (k : Fin d × Bool) (hk : phaseMove x k = y) :
    place r hl y ∈ torusNbr (place r hl x) := by
  rw [mem_torusNbr]
  refine ⟨k.1,Or.inl ?_,?_⟩
  · have ha := place_val hl hr hx k.1
    have hb := place_val hl hr hy k.1
    have he := congrFun hk k.1
    simp only [phaseMove,Function.update_self] at he
    unfold coordGap
    split_ifs at he <;> omega
  intro j hj
  apply Fin.ext
  have ha := place_val hl hr hx j
  have hb := place_val hl hr hy j
  have he := congrFun hk j
  rw [phaseMove,Function.update_of_ne hj] at he
  omega

theorem cube_periodic (hK : 0 ≤ β*J) (hl : 3 ≤ L) (hr : 2*r+1 ≤ L) (x y : PhaseSite d) :
    finiteCorr (β*J) (cube d r) x y ≤ corr J β (place r hl x) (place r hl y) :=
  to_periodic hK _ x y _ (place_inj d hl hr) (place_adj hl hr)

end Susc.Free
end
end IsingStability.Stopped
