import EventPoisson
import IncrementCounts

/-! # Counting events of site-dependent Borel types -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open ClockPast UniformMark MeasureTheory
open scoped ENNReal

variable {d R n : ℕ} {s : Finset ℝ} {J h β : ℝ} {K I : Type}

/-- Count each occurrence, forgetting the bin and local ordinal. -/
def markedCount (f : ClockCube d R → Set Mark) (y : TrueWord d R s) : ℕ := by
  classical
  exact (y.map (fun p => if p.2.2.2 ∈ f p.1 then (1 : ℕ) else 0)).sum

def markArea (f : ClockCube d R → Set Mark) : ℝ :=
  ∑ x, (unitLaw (f x)).toReal

theorem markArea_nonneg (f : ClockCube d R → Set Mark) : 0 ≤ markArea f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem markArea_value (f : ClockCube d R → Set Mark) :
    ENNReal.ofReal (markArea f) = ∑ x, unitLaw (f x) := by
  rw [markArea,ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  simp [ENNReal.ofReal_toReal (measure_ne_top _ _)]

def labelWord (g : ClockCube d R → Mark → K) (y : TrueWord d R s) :=
  y.map (fun p => g p.1 p.2.2.2)

def labelSet (g : ClockCube d R → Mark → K) (k : K) (x : ClockCube d R) :=
  {v | g x v = k}

theorem labelWord_box (g : ClockCube d R → Mark → K) (u : Fin n → ClockCube d R)
    (q : Fin n → K) (y : TrueWord d R (clockBins d J h β)) :
    orderedBox (J := J) (h := h) (β := β) u (fun j => labelSet g (q j) (u j)) y ↔
    y.map Prod.fst = List.ofFn u ∧ labelWord g y = List.ofFn q := by
  constructor
  · rintro ⟨v,hv,he⟩
    have h₁ := congrArg (List.map Prod.fst) he
    have h₂ := congrArg (List.map (fun p => g p.1 p.2)) he
    have hq : (fun j => g (u j) (v j)) = q := funext hv
    exact ⟨by simpa [Function.comp_def] using h₁,
      by simpa [labelWord,Function.comp_def,hq] using h₂⟩
  have ex : ∃ m, ∃ v : Fin m → ClockCube d R × RingKey d × ↥(clockBins d J h β) × Mark,
      y = List.ofFn v := ⟨_,y.get,(List.ofFn_get y).symm⟩
  obtain ⟨m,v,rfl⟩ := ex
  rintro ⟨h₁,h₂⟩
  have hl : m = n := by simpa using congrArg List.length h₁
  subst n
  simp only [List.map_ofFn,List.ofFn_injective.eq_iff,labelWord,Function.comp_def] at h₁ h₂
  refine ⟨fun j => (v j).2.2.2,?_,?_⟩
  · intro j
    rw [← h₁,← h₂]
    rfl
  · rw [List.map_ofFn,← h₁]
    rfl

theorem count_profile [DecidableEq K] (g : ClockCube d R → Mark → K) (q : Fin n → K)
    (y : TrueWord d R s) (h : labelWord g y = List.ofFn q) (k : K) :
    markedCount (labelSet g k) y = clockProfile q k := by
  classical
  have he := congrArg (fun l : List K => (l.map (fun a => if a = k then 1 else 0)).sum) h
  simp only [labelWord,List.map_map,List.map_ofFn,List.sum_ofFn,Function.comp_def] at he
  rw [clockProfile_sum_rings,← he,markedCount]
  congr 2
  funext p
  by_cases hp : g p.1 p.2.2.2 = k <;> simp [labelSet,hp]

theorem labelArea_sum [Fintype K] (g : ClockCube d R → Mark → K)
    (hg : ∀ k x, MeasurableSet (labelSet g k x)) :
    ∑ k, markArea (labelSet g k) = (Fintype.card (ClockCube d R) : ℝ) := by
  have ha (x : ClockCube d R) : ∑ k, (unitLaw (labelSet g k x)).toReal = 1 := by
    have hu : (⋃ k, labelSet g k x) = Set.univ := by ext v; simp [labelSet]
    have hh : Pairwise (Function.onFun Disjoint (fun k => labelSet g k x)) :=
      fun _ _ h => Set.disjoint_left.mpr fun _ hp hq => h (Eq.trans (Eq.symm hp) hq)
    have ht := measure_iUnion hh (fun k => hg k x) (μ := unitLaw)
    rw [hu,measure_univ,tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),← ht,ENNReal.toReal_one]
  rw [show (∑ k, markArea (labelSet g k)) = _ from Finset.sum_comm]
  simp [ha]


theorem tsum_counts [Fintype I] (f : I → ℕ → ℝ≥0∞) :
    (∑' n : I → ℕ, ∏ i, f i (n i)) = ∏ i, ∑' m, f i m := by
  classical
  revert f
  refine Fintype.induction_empty_option
    (P := fun I [Fintype I] => ∀ f : I → ℕ → ℝ≥0∞,
      (∑' n : I → ℕ, ∏ i, f i (n i)) = ∏ i, ∑' m, f i m) ?_ ?_ ?_ I
  · intro α β hβ e ih f
    let _ := Fintype.ofEquiv β e.symm
    let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
    rw [← (E.symm).tsum_eq,← e.prod_comp (fun i => ∑' m, f i m),← ih (fun i => f (e i))]
    apply tsum_congr
    intro n
    rw [← e.prod_comp (fun i => f i ((E.symm n) i))]
    simp [E,Equiv.arrowCongr]
  · intro f
    simp
  intro α _ ih f
  let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd
  rw [← E.symm.tsum_eq,tsum_prod',Fintype.prod_option,← ih (fun i => f (some i)),
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro m
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Fintype.prod_option]
  rfl

theorem poisson_mass_sum (v : ℝ) (hv : 0 ≤ v) :
    (∑' n, ENNReal.ofReal (poissonWeight v n)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (poisson_weight_nonneg _ hv) (poisson_weight_sum v).summable,
    (poisson_weight_sum v).tsum_eq,ENNReal.ofReal_one]


section
variable [Fintype K] [DecidableEq K]

theorem power_by_profile (ρ : K → ℝ) (u : Fin n → K) :
    (∏ j, ρ (u j)) = ∏ k, ρ k ^ clockProfile u k := by
  rw [← Fintype.prod_fiberwise' u ρ]
  simp [clockProfile]

theorem mark_multinomial (A : Type) [Fintype A] (t : ℝ) (ρ : K → ℝ)
    (ha : ∑ k, ρ k = (Fintype.card A : ℝ)) (u : Fin n → K) :
    (∑ v : {v : Fin n → K // clockProfile v = clockProfile u},
        orderedClockMass A t n * ∏ j, ρ (v.val j)) =
      ∏ k, poissonWeight (t * ρ k) (clockProfile u k) := by
  let C := Fintype.card {v : Fin n → K // clockProfile v = clockProfile u}
  have hC : (C:ℝ) * (∏ i, ((clockProfile u i).factorial:ℝ)) = n.factorial := by
    exact_mod_cast clockProfile_factorial u
  have hd : 0 < (∏ i, ((clockProfile u i).factorial:ℝ)) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have he (v : {v : Fin n → K // clockProfile v = clockProfile u}) :
      (∏ j, ρ (v.val j)) = ∏ k, ρ k ^ clockProfile u k := by
    rw [power_by_profile,v.property]
  simp only [he,poissonWeight,orderedClockMass,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,mul_pow]
  rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum,ha,
    Finset.prod_pow_eq_pow_sum,clockProfile_sum,div_mul_eq_mul_div,← mul_div_assoc,
    mul_comm t (Fintype.card A:ℝ),div_eq_div_iff (by positivity) hd.ne']
  conv_rhs => rw [← hC]
  unfold C
  ring

theorem mark_factor (A : Type) [Fintype A] (t : ℝ) (ht : 0 ≤ t) (ρ : K → ℝ)
    (hρ : ∀ k, 0 ≤ ρ k) (ha : ∑ k, ρ k = (Fintype.card A : ℝ)) (u : Fin n → K) :
    (∑ v : {v : Fin n → K // clockProfile v = clockProfile u},
        ENNReal.ofReal (orderedClockMass A t n) * ∏ j, ENNReal.ofReal (ρ (v.val j))) =
      ∏ k, ENNReal.ofReal (poissonWeight (t * ρ k) (clockProfile u k)) := by
  have h := congrArg ENNReal.ofReal (mark_multinomial A t ρ ha u)
  rw [ENNReal.ofReal_prod_of_nonneg (fun k _ =>
    poisson_weight_nonneg _ (mul_nonneg ht (hρ k)) _)] at h
  have hp : 0 ≤ orderedClockMass A t n := by unfold orderedClockMass; positivity
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hp
    (Finset.prod_nonneg fun j _ => hρ _))] at h
  simp only [ENNReal.ofReal_mul hp, ENNReal.ofReal_prod_of_nonneg (fun _ _ => hρ _)] at h
  exact h


end

theorem list_as_fn {X : Type} (l : List X) (h : l.length = n) :
    ∃ f : Fin n → X, l = List.ofFn f := by
  subst n
  exact ⟨l.get,(List.ofFn_get _).symm⟩

variable {a b : I → Span} {r : I → ℕ} {N : I → ℕ}
namespace Schedule
variable (S : Schedule d J h β)

def markedRings (R : ℕ) (a b : Span) (ω : Space d) :=
  S.rawRings (sampler _ (clockBins_bounds d J h β) ω.2) R a b ω.1

theorem label_order [Fintype I] (hd : 0 < d) (hab : ∀ i, a i ≤ b i)
    (hs : Separated a b Finset.univ)
    (g : ∀ i, ClockCube d (r i) → Mark → K)
    (hg : ∀ i k x, MeasurableSet (labelSet (g i) k x)) (q : ∀ i, Fin (N i) → K) :
    MeasurableSet {ω | ∀ i, labelWord (g i) (S.markedRings (r i) (a i) (b i) ω) =
      List.ofFn (q i)} ∧
    common d {ω | ∀ i, labelWord (g i) (S.markedRings (r i) (a i) (b i) ω) =
      List.ofFn (q i)} =
      ∏ i, ENNReal.ofReal (orderedClockMass (ClockCube d (r i)) ((b i).val-(a i).val) (N i)) *
        ∏ j, ENNReal.ofReal (markArea (labelSet (g i) (q i j))) := by
  classical
  let U := ∀ i, Fin (N i) → ClockCube d (r i)
  let E (u : U) (i : I) (j : Fin (N i)) := labelSet (g i) (q i j) (u i j)
  let A (u : U) := S.intervalBoxes r a b u (E u)
  let y (ω : Space d) (i : I) := S.markedRings (r i) (a i) (b i) ω
  have iffA (ω : Space d) (u : U) : ω ∈ A u ↔ ∀ i,
      (y ω i).map Prod.fst = List.ofFn (u i) ∧ labelWord (g i) (y ω i) = List.ofFn (q i) :=
    forall_congr' fun i => labelWord_box (g i) (u i) (q i) (y ω i)
  have eq : {ω | ∀ i, labelWord (g i) (S.markedRings (r i) (a i) (b i) ω) =
      List.ofFn (q i)} = ⋃ u, A u := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,iffA]
    constructor
    · intro hh
      have ex (i : I) : ∃ u : Fin (N i) → ClockCube d (r i),
          (y ω i).map Prod.fst = List.ofFn u := by
        have h : ((y ω i).map Prod.fst).length = N i := by
          simpa [labelWord,y] using congrArg List.length (hh i)
        exact list_as_fn _ h
      choose u hu using ex
      exact ⟨u,fun i => ⟨hu i,hh i⟩⟩
    rintro ⟨_,h⟩ i
    exact (h i).2
  have ds : Pairwise (Function.onFun Disjoint A) := by
    intro u v h
    exact Set.disjoint_left.mpr fun ω hu hv => h (funext fun i =>
      List.ofFn_injective (((iffA ω u).mp hu i).1.symm.trans ((iffA ω v).mp hv i).1))
  have hm (u : U) := S.raw_poisson hd hab hs r u (E u) (fun _ _ => hg _ _ _)
  rw [eq,measure_iUnion ds (fun u => (hm u).1),tsum_fintype]
  refine ⟨MeasurableSet.iUnion (fun u => (hm u).1),?_⟩
  simp_rw [markArea_value,Fintype.prod_sum,Finset.mul_sum]
  rw [Fintype.prod_sum]
  apply Fintype.sum_congr
  exact fun u => (hm u).2

end Schedule

end ClockGrid
end
end IsingStability.Stopped

