import Cone25Chain

/-! # Single-factorial tail for the entire ancestor cone -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast

variable {A B : Type} [Fintype A] [Fintype B]
    (s : Finset ℝ) (e : A ↪ B) (N : B → Finset B) (depth : B → ℕ) (k : ℕ)

def chainSum {n : ℕ} (a : Fin n → Toss B s) : ℝ :=
  ∑ i : A, eventFlag (escapes N depth k (e i) a)

variable [Nonempty B]
theorem chainMean
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
     (D : ℕ) (hdeg : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (m : ℕ) (hm : ∀ i, depth (e i) + m ≤ k) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∑ u : Fin n → B, ∑ v : Fin n → ↥s, orderedClockMass B t n * cellProduct s v *
      chainSum s e N depth k (clockEncode s (u,v))) ≤
    (Fintype.card A:ℝ) * (poissonWeight (Fintype.card B*t) n *
      speedBin D true n m (1/(Fintype.card B:ℝ))) := by
  have hr : 0 < (Fintype.card B:ℝ) := by positivity
  have hsize : (Fintype.card B:ℝ) * (1/(Fintype.card B:ℝ)) ≤ 1 := by
    rw [mul_one_div,div_self hr.ne']
  have ht' : 0 ≤ poissonWeight (Fintype.card B*t) n := by
    unfold poissonWeight
    positivity
  rw [clockEncode_average s t (chainSum s e N depth k),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ht'
  simp only [chainSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (i : A) :
      wordEvent (tossMass B s (1/(Fintype.card B:ℝ))) n
          (escapes N depth k (e i)) ≤
        speedBin D true n m (1/(Fintype.card B:ℝ)) := by
    refine local_escape_binomial s id (fun x {_} => escapes N depth k x)
      hs h1 _ (by positivity) hsize N depth D k hdeg hstep ?_ ?_ n m (e i) (hm i)
    · rintro x hx a ⟨z,h,hz⟩
      exact hx.not_ge ((show x = z from h).symm ▸ hz)
    · exact fun {_} x _ t a => (escapes_snoc N depth k x t a).mp
  apply (Finset.sum_le_sum (fun i _ => hh i)).trans
  simp

def breaks (a : ClockRecord B s) : Prop :=
  ∃ i, escapes N depth k (e i) (clockEncode s a.2)

theorem breaks_bound
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
     (D : ℕ) (hD : 0 < D) (hdeg : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : ∀ i, depth (e i) + m ≤ k) (u : ℝ) (hu : 0 ≤ u) :
    (∑' a, clockRecordWeight s u a * eventFlag (breaks s e N depth k a)) ≤
      (Fintype.card A:ℝ) * (((D:ℝ)*u)^m / (m.factorial:ℝ) / (D:ℝ)) := by
  have hpos : 0 < (Fintype.card B : ℝ) := by positivity
  have hh := (massTest_sum (clockRecordWeight_one s B hs h1 hu).summable
    (clockRecordWeight_nonneg s hs hu) (fun a => eventFlag (breaks s e N depth k a))
    (fun _ => by unfold eventFlag; split <;> simp)).hasSum
  rw [sum_finite_fibers _ (fun a => mul_nonneg (clockRecordWeight_nonneg s hs hu a)
    (eventFlag_nonneg _))] at hh
  simp only [Fintype.sum_prod_type] at hh
  refine hasSum_le ?_ hh
    ((poisson_moment D m hm hD (Fintype.card B) u hpos).mul_left (Fintype.card A:ℝ))
  intro n
  refine le_trans ?_ (chainMean s e N depth k hs h1 D hdeg hstep m hbuf u hu n)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  let a : ClockRecord B s := ⟨n,x,y⟩
  refine mul_le_mul_of_nonneg_left ?_ (clockRecordWeight_nonneg s hs hu a)
  change eventFlag (breaks s e N depth k a) ≤ chainSum s e N depth k (clockEncode s a.2)
  by_cases he : breaks s e N depth k a
  · rw [eventFlag,ite_eq_left he]
    obtain ⟨i,hi⟩ := he
    rw [chainSum,← show eventFlag (escapes N depth k (e i)
      (clockEncode s a.2)) = 1 from ite_eq_left hi]
    exact Finset.single_le_sum (f := fun j => eventFlag (escapes N depth k (e j)
      (clockEncode s a.2))) (fun _ _ => eventFlag_nonneg _) (Finset.mem_univ _)
  rw [eventFlag,ite_eq_right he]
  exact Finset.sum_nonneg fun _ _ => eventFlag_nonneg _

end ClockGrid
end
end IsingStability.Stopped


/-! # A clock-only geometry test controls all exterior choices -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U n : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Paths Ω d J h β}

def outside (hr : R ≤ U) (w : Record d J h β U) : Prop :=
  breaks (clockBins d J h β) (clockInclude d hr) torusNbr
    (torusDepth (clockCentre d U)) (U+1) w

theorem outside_of_reach (hr : R ≤ U) (w : Record d J h β U) (hw : reach hr w) :
    outside hr w := by
  obtain ⟨i,hi⟩ := hw
  refine ⟨i,escapes_of_influence torusNbr _ _ (torusProb J h β) ?_ _ _ hi⟩
  intro j σ τ ha
  have hs : (∑ l ∈ torusNbr j, spinSign (σ l)) = ∑ l ∈ torusNbr j, spinSign (τ l) :=
    Finset.sum_congr rfl fun l hl => congrArg spinSign (ha l hl)
  simp only [torusProb,graphField,hs]

theorem outside_prefix (hr : R ≤ U) (a b : Record d J h β U) (ha : outside hr a) :
    outside hr (clockConcat _ a b) := by
  obtain ⟨i,z,hz,h⟩ := ha
  exact ⟨i,z,ancestor_prefix torusNbr a b _ z hz,h⟩

omit [MeasurableSpace Ω] in
theorem CoherentPath.outside_mono {t : Ω} (hc : CoherentPath P t) (hr : R ≤ U)
    {x y : Span} (hxy : x ≤ y) (ha : outside hr (P U t x).1) :
    outside hr (P U t y).1 := by
  rw [← (hc.segment U hxy).1]
  exact outside_prefix hr _ _ ha

theorem outside_bound (hd : 0 < d) (J h β : ℝ) (hRU : R ≤ U) (m : ℕ) (hm : 1 ≤ m)
    (hbuf : d*(R+1)+m ≤ U+1) (x : Span) :
    pushMass (outside hRU) (clockRecordWeight (clockBins d J h β) x.val) True ≤
      clockTail d R m x.val := by
  have : Nonempty (ClockCube d U) := ⟨clockCentre d U⟩
  have ht := clockRecordWeight_one _ (ClockCube d U) (clockBins_bounds d J h β)
    (heatThresholds_one _) x.property
  have he : HasSum (fun w : Record d J h β U =>
      clockRecordWeight _ x.val w * eventFlag (outside hRU w))
      (pushMass (outside hRU) (clockRecordWeight (clockBins d J h β) x.val) True) := by
    apply (pushMass_indicator (outside hRU) _ ht.summable True).congr_fun
    intro w
    by_cases hw : outside hRU w <;> simp [eventFlag,hw]
  rw [← he.tsum_eq,clockTail,← torusSite_card d (2*R+3)]
  refine breaks_bound _ _ torusNbr _ _ (clockBins_bounds d J h β) (heatThresholds_one _)
    (2*d) (by positivity) (fun i => (torusNbr_card (by omega) i).le)
    (torusDepth_step _) m hm ?_ x.val x.property
  · intro i
    exact (Nat.add_le_add_right (clockInclude_depth_bound hRU i) m).trans hbuf

theorem HeatLaw.outside_risk (hp : HeatLaw μ P) (hd : 0 < d) (hr : R ≤ U)
    (x : Span) (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    μ {t | outside hr (P U t x).1} ≤ ENNReal.ofReal (clockTail d R m x.val) := by
  rw [hp.words]
  exact ENNReal.ofReal_le_ofReal (outside_bound hd J h β hr m hm hbuf x)

end ClockGrid
end
end IsingStability.Stopped

