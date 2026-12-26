import MarkCountLabel

/-! # Independent Poisson counts for an arbitrary finite Borel classification -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}

variable [Fintype K] [DecidableEq K]

theorem label_profiles (g : ClockCube d R → Mark → K) (y : TrueWord d R s)
    (u : Fin n → K) :
    (∀ k, markedCount (labelSet g k) y = clockProfile u k) ↔
      ∃ v : {v : Fin n → K // clockProfile v = clockProfile u}, labelWord g y = List.ofFn v.val := by
  constructor
  · intro hc
    have ex : ∃ m, ∃ w : Fin m → K, labelWord g y = List.ofFn w :=
      ⟨_,(labelWord g y).get,(List.ofFn_get _).symm⟩
    obtain ⟨m,w,hw⟩ := ex
    have hp : clockProfile w = clockProfile u := funext fun k =>
      (count_profile g w y hw k).symm.trans (hc k)
    have hn : m = n := by rw [← clockProfile_sum w,hp,clockProfile_sum]
    subst m
    exact ⟨⟨w,hp⟩,hw⟩
  rintro ⟨v,hv⟩ k
  rw [count_profile g v.val y hv,v.property]

namespace Schedule
variable (S : Schedule d J h β) [Fintype I] {a b : I → Span} {r : I → ℕ}

theorem label_poisson (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (g : ∀ i, ClockCube d (r i) → Mark → K)
    (hg : ∀ i k x, MeasurableSet (labelSet (g i) k x)) (c : I → K → ℕ) :
    MeasurableSet {ω | ∀ i k, markedCount (labelSet (g i) k)
      (S.markedRings (r i) (a i) (b i) ω) = c i k} ∧
    common d {ω | ∀ i k, markedCount (labelSet (g i) k)
      (S.markedRings (r i) (a i) (b i) ω) = c i k} =
      ∏ i, ∏ k, ENNReal.ofReal (poissonWeight
        (((b i).val-(a i).val) * markArea (labelSet (g i) k)) (c i k)) := by
  classical
  choose N u hu using fun i => profile_exists (c i)
  have hc : c = fun i => clockProfile (u i) := (funext hu).symm
  rw [hc]
  let V (i : I) := {v : Fin (N i) → K // clockProfile v = clockProfile (u i)}
  let y (ω : Space d) (i : I) := S.markedRings (r i) (a i) (b i) ω
  let A (v : ∀ i, V i) := {ω | ∀ i, labelWord (g i) (y ω i) = List.ofFn (v i).val}
  have eq : {ω | ∀ i k, markedCount (labelSet (g i) k) (y ω i) = clockProfile (u i) k} =
      ⋃ v, A v := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,A,label_profiles]
    constructor
    · intro h
      choose v hv using h
      exact ⟨v,hv⟩
    rintro ⟨v,hv⟩ i
    exact ⟨v i,hv i⟩
  have ds : Pairwise (Function.onFun Disjoint A) := by
    intro v w h
    exact Set.disjoint_left.mpr fun _ hv hw => h (funext fun i => Subtype.ext
      (List.ofFn_injective ((hv i).symm.trans (hw i))))
  have hm (v : ∀ i, V i) := S.label_order hd hab hs g hg (fun i => (v i).val)
  let p (i : I) (v : V i) :=
    ENNReal.ofReal (orderedClockMass (ClockCube d (r i)) ((b i).val-(a i).val) (N i)) *
      ∏ j, ENNReal.ofReal (markArea (labelSet (g i) (v.val j)))
  have hp (i : I) : (∑ v, p i v) = ∏ k, ENNReal.ofReal (poissonWeight
      (((b i).val-(a i).val) * markArea (labelSet (g i) k)) (clockProfile (u i) k)) :=
    mark_factor _ _ (sub_nonneg.mpr (show (a i).val ≤ (b i).val from hab i)) _
      (fun _ => markArea_nonneg _) (labelArea_sum _ (hg i)) (u i)
  rw [eq,measure_iUnion ds (fun v => (hm v).1),tsum_fintype]
  refine ⟨MeasurableSet.iUnion (fun v => (hm v).1),?_⟩
  simp_rw [← hp]
  rw [Fintype.prod_sum]
  apply Fintype.sum_congr
  exact fun v => (hm v).2

end Schedule

end ClockGrid
end
end IsingStability.Stopped

