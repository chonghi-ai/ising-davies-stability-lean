import Free26Boundary

/-! # Finite-set monotonicity, translation and the thermodynamic two-point function -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free

open Filter Topology
variable {d : ℕ} {K : ℝ}

/-- A translated embedding can be used before adding any missing bonds. -/
theorem translated (hK : 0 ≤ K) {A B : Finset (PhaseSite d)} (x y z : PhaseSite d)
    (ht : ∀ i ∈ A, i + z ∈ B) :
    finiteCorr K A x y ≤ finiteCorr K B (x+z) (y+z) := by
  by_cases hx : x ∈ A
  case neg => simpa only [finiteCorr,hx,dite_eq_right,not_false_eq_true] using
    finiteCorr_nonneg hK B (x+z) (y+z)
  by_cases hy : y ∈ A
  case neg => simpa only [finiteCorr,hx,hy,dite_eq_right,dite_eq_left,not_false_eq_true] using
    finiteCorr_nonneg hK B (x+z) (y+z)
  rw [finiteCorr_mem K hx hy,finiteCorr_mem K (ht x hx) (ht y hy)]
  let p (i : ↥A) : ↥B := ⟨i.val + z,ht i.val i.property⟩
  have hi : Function.Injective p :=
    fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  refine pair_subgraph hK hi ?_ _ _
  intro i j hij
  obtain ⟨k,hk⟩ := (bonds_mem A i j).mp hij
  apply (bonds_mem B _ _).mpr
  exact ⟨k,(phaseMove_add i.val z k).trans (congrArg (· + z) hk)⟩

theorem finiteCorr_mono (hK : 0 ≤ K) (x y : PhaseSite d) :
    Monotone (fun A => finiteCorr K A x y) := by
  intro A B hab
  simpa only [add_zero] using translated (A := A) (B := B) hK x y 0
    (fun i hi => by rw [add_zero]; exact hab hi)

def limitCorr (K : ℝ) (x y : PhaseSite d) :=
  ⨆ A : Finset (PhaseSite d), finiteCorr K A x y

def G (K : ℝ) (z : PhaseSite d) := limitCorr K 0 z

theorem bounded (K : ℝ) (x y : PhaseSite d) :
    BddAbove (Set.range (fun A => finiteCorr K A x y)) :=
  ⟨1,by rintro _ ⟨A,rfl⟩; exact finiteCorr_one K A x y⟩

theorem finiteCorr_le (K : ℝ) (A : Finset (PhaseSite d)) (x y : PhaseSite d) :
    finiteCorr K A x y ≤ limitCorr K x y := le_ciSup (bounded K x y) A

theorem limit_nonneg (hK : 0 ≤ K) (z : PhaseSite d) : 0 ≤ G K z :=
  (finiteCorr_nonneg hK ∅ 0 z).trans (finiteCorr_le K ∅ 0 z)

theorem limit_translate_le (hK : 0 ≤ K) (x y z : PhaseSite d) :
    limitCorr K x y ≤ limitCorr K (x+z) (y+z) := by
  apply ciSup_le
  intro A
  let B := A.image (fun i => i+z)
  exact (translated (B := B) hK x y z (fun i hi =>
    Finset.mem_image_of_mem (fun i => i+z) hi)).trans (finiteCorr_le K B _ _)

theorem limit_translate (hK : 0 ≤ K) (x y : PhaseSite d) :
    limitCorr K x y = G K (y-x) := by
  unfold G
  exact le_antisymm
    (by simpa only [add_neg_cancel,sub_eq_add_neg] using limit_translate_le hK x y (-x))
    (by simpa only [zero_add,sub_add_cancel] using limit_translate_le hK 0 (y-x) x)

theorem free_tendsto (hK : 0 ≤ K) (x y : PhaseSite d) :
    Tendsto (fun A : Finset (PhaseSite d) => finiteCorr K A x y) atTop (𝓝 (G K (y-x))) := by
  rw [← limit_translate hK x y]
  exact tendsto_atTop_ciSup (finiteCorr_mono hK x y) (bounded K x y)

end Susc.Free
end
end IsingStability.Stopped
