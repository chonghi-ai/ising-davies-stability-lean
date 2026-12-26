import MarkCountProfile

/-! # Joint laws for disjoint measured mark sections, with an unobserved remainder -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}


/-- Return the unique cell of the test family or leave an event uncounted. -/
def chooseLabel (E : K → ClockCube d R → Set Mark) (x : ClockCube d R) (v : Mark) : Option K := by
  classical
  exact if h : ∃ k, v ∈ E k x then some h.choose else none

theorem choose_some (E : K → ClockCube d R → Set Mark)
    (hd : ∀ x, Pairwise (Function.onFun Disjoint (fun k => E k x))) (k : K) :
    labelSet (chooseLabel E) (some k) = E k := by
  funext x
  ext v
  change chooseLabel E x v = some k ↔ v ∈ E k x
  by_cases h : ∃ k, v ∈ E k x
  · rw [chooseLabel,dite_eq_left h,Option.some.injEq]
    constructor
    · exact fun he => he ▸ h.choose_spec
    intro hv
    by_contra he
    exact Set.disjoint_left.mp (hd x he) h.choose_spec hv
  · have hn : v ∉ E k x := fun hv => h ⟨k,hv⟩
    simp [chooseLabel,h,hn]

theorem choose_none (E : K → ClockCube d R → Set Mark) (x : ClockCube d R) :
    labelSet (chooseLabel E) none x = (⋃ k, E k x)ᶜ := by
  ext v
  change chooseLabel E x v = none ↔ _
  by_cases h : ∃ k, v ∈ E k x
  · obtain ⟨k,hk⟩ := h
    simp only [chooseLabel,dite_eq_left (show ∃ k, v ∈ E k x from ⟨k,hk⟩),
      Set.mem_compl_iff,Set.mem_iUnion,reduceCtorEq,false_iff,not_not]
    exact ⟨k,hk⟩
  · rw [chooseLabel,dite_eq_right h]
    simpa using h

theorem choose_measurable [Fintype K] (E : K → ClockCube d R → Set Mark)
    (hd : ∀ x, Pairwise (Function.onFun Disjoint (fun k => E k x)))
    (hm : ∀ k x, MeasurableSet (E k x)) :
    ∀ k x, MeasurableSet (labelSet (chooseLabel E) k x)
  | none, x => by rw [choose_none]; exact (MeasurableSet.iUnion fun k => hm k x).compl
  | some k, x => by rw [choose_some E hd]; exact hm k x

namespace Schedule
variable (S : Schedule d J h β) [Fintype I] [Fintype K]
    {a b : I → Span} {r : I → ℕ}

/-- Independent Poisson counts on deterministic disjoint time slabs, each with
its own window and any finite family of site-dependent disjoint mark sets. -/
theorem marked_poisson (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (hdj : ∀ i x, Pairwise (Function.onFun Disjoint (fun k => E i k x)))
    (hm : ∀ i k x, MeasurableSet (E i k x)) (c : I → K → ℕ) :
    MeasurableSet {ω | ∀ i k, markedCount (E i k)
      (S.markedRings (r i) (a i) (b i) ω) = c i k} ∧
    common d {ω | ∀ i k, markedCount (E i k)
      (S.markedRings (r i) (a i) (b i) ω) = c i k} =
      ∏ i, ∏ k, ENNReal.ofReal (poissonWeight
        (((b i).val-(a i).val) * markArea (E i k)) (c i k)) := by
  classical
  let g (i : I) := chooseLabel (E i)
  let C (m : I → ℕ) (i : I) : Option K → ℕ := fun
    | none => m i
    | some k => c i k
  let y (ω : Space d) (i : I) := S.markedRings (r i) (a i) (b i) ω
  let A (m : I → ℕ) := {ω | ∀ i k, markedCount (labelSet (g i) k) (y ω i) = C m i k}
  let u (i : I) := ((b i).val-(a i).val) * markArea (labelSet (g i) none)
  let p (i : I) (k : K) := ENNReal.ofReal (poissonWeight
    (((b i).val-(a i).val) * markArea (E i k)) (c i k))
  have ha (m : I → ℕ) := S.label_poisson hd hab hs g
    (fun i => choose_measurable _ (hdj i) (hm i)) (C m)
  have eq : {ω | ∀ i k, markedCount (E i k) (y ω i) = c i k} = ⋃ m, A m := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,A]
    constructor
    · intro hh
      refine ⟨fun i => markedCount (labelSet (g i) none) (y ω i),?_⟩
      intro i k
      cases k with
      | none => rfl
      | some k =>
        rw [show labelSet (g i) (some k) = E i k from choose_some _ (hdj i) k]
        exact hh i k
    rintro ⟨m,hh⟩ i k
    rw [← choose_some _ (hdj i) k]
    exact hh i (some k)
  have hds : Pairwise (Function.onFun Disjoint A) := by
    intro m n h
    exact Set.disjoint_left.mpr fun _ hm hn =>
      h (funext fun i => (hm i none).symm.trans (hn i none))
  have val (m : I → ℕ) : common d (A m) =
      (∏ i, ENNReal.ofReal (poissonWeight (u i) (m i))) * ∏ i, ∏ k, p i k := by
    refine (ha m).2.trans ?_
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_option]
    apply congrArg (ENNReal.ofReal (poissonWeight (u i) (m i)) * ·)
    apply Finset.prod_congr rfl
    intro k _
    rw [show labelSet (g i) (some k) = E i k from choose_some _ (hdj i) k]
  have hu (i : I) : 0 ≤ u i :=
    mul_nonneg (sub_nonneg.mpr (show (a i).val ≤ (b i).val from hab i)) (markArea_nonneg _)
  rw [eq,measure_iUnion hds (fun m => (ha m).1)]
  refine ⟨MeasurableSet.iUnion (fun m => (ha m).1),?_⟩
  simp_rw [val]
  rw [ENNReal.tsum_mul_right,tsum_counts (fun i n => ENNReal.ofReal (poissonWeight (u i) n))]
  simp only [poisson_mass_sum _ (hu _),Finset.prod_const_one,one_mul,p]

end Schedule

end ClockGrid
end
end IsingStability.Stopped

