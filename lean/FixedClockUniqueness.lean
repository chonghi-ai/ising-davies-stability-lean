import ProjectClockCube
import WindowClosure
import RangeGeometry
import ThermoUniform
import ClockProjective

/-! ## UniqueClockTV -/
/-!
# Total variation of a countable clock joint law

We use half the sum of absolute differences. The test attaining this
distance is allowed to depend on the full clock record and both terminals.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A : Type} {s : Finset ℝ}

def clockTV (s : Finset ℝ) (q w : ClockJoint A s) : ℝ :=
  (∑' z, |clockJointMass s q z - clockJointMass s w z|) / 2

theorem clockTV_nonneg (q w : ClockJoint A s) : 0 ≤ clockTV s q w :=
  div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem clockTV_zero {q w : ClockJoint A s} (hq : Summable (clockJointMass s q))
    (hw : Summable (clockJointMass s w)) :
    clockTV s q w = 0 ↔ q = w := by
  constructor
  · intro he
    funext n u m U
    have hz := le_hasSum (hq.sub hw).abs.hasSum (⟨⟨n,u,m⟩,U⟩ : ClockAtom A s)
      (fun _ _ => abs_nonneg _)
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply hz.trans
    unfold clockTV at he
    exact (div_eq_zero_iff.mp he).resolve_right (by norm_num) |>.le
  · rintro rfl
    simp [clockTV]

theorem clock_test_sum {q : ClockJoint A s} (hq : Summable (clockJointMass s q))
    (hn : ∀ n u m U, 0 ≤ q n u m U) (F : ClockAtom A s → ℝ)
    (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun z => clockJointMass s q z * F z) :=
  Summable.of_nonneg_of_le (fun z => mul_nonneg (hn _ _ _ _) (hF z).1)
    (fun z => mul_le_of_le_one_right (hn _ _ _ _) (hF z).2) hq

theorem clockTV_test {q w : ClockJoint A s} (hq : HasSum (clockJointMass s q) 1)
    (hw : HasSum (clockJointMass s w) 1)
    (hn : ∀ n u m U, 0 ≤ q n u m U) (ho : ∀ n u m U, 0 ≤ w n u m U)
    (C : ℝ) (h : ∀ F : ClockAtom A s → ℝ, (∀ z, F z ∈ Set.Icc (0:ℝ) 1) →
      (∑' z, clockJointMass s q z * F z) - (∑' z, clockJointMass s w z * F z) ≤ C) :
    clockTV s q w ≤ C := by
  let a := clockJointMass s q
  let b := clockJointMass s w
  let F (z : ClockAtom A s) : ℝ := if b z ≤ a z then 1 else 0
  have hF (z) : F z ∈ Set.Icc (0:ℝ) 1 := by unfold F; split <;> simp
  have hs := ((clock_test_sum hq.summable hn F hF).hasSum.sub
    (clock_test_sum hw.summable ho F hF).hasSum).mul_left 2
  have he := hs.sub (hq.sub hw)
  have ha : HasSum (fun z => |a z - b z|) (2 * ((∑' z, a z * F z) -
      (∑' z, b z * F z)) - (1-1)) := by
    apply he.congr_fun
    intro z
    symm
    change 2 * (a z * F z - b z * F z) - (a z - b z) = _
    unfold F
    split
    · rename_i hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      ring
    · rename_i hz
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))]
      ring
  unfold clockTV
  rw [ha.tsum_eq]
  change (2 * ((∑' z, clockJointMass s q z * F z) -
    (∑' z, clockJointMass s w z * F z)) - (1-1)) / 2 ≤ C
  linarith only [h F hF]

end
end IsingStability.Stopped

/-! ## UniqueClockSlice -/
/-! # Layering a test on projected joint atoms by the ambient ring count -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B : Type} [Fintype B] [DecidableEq B]
    (s : Finset ℝ) (e : A ↪ B) (q : ClockJoint B s) (F : ClockAtom A s → ℝ)

def clipLayer (n : ℕ) : ℝ :=
  ∑ u, ∑ m, ∑ U, q n u m U * F (clipAtom s e ⟨⟨n,u,m⟩,U⟩)

theorem clipLayer_sum (hq : Summable (clockJointMass s q)) (hn : ∀ n u m U, 0 ≤ q n u m U)
    (hF : ∀ a, F a ∈ Set.Icc (0:ℝ) 1) :
    HasSum (clipLayer s e q F)
      (∑' a, clockJointMass s (projectJoint s e q) a * F a) := by
  have h := (clock_test_sum hq hn (F ∘ clipAtom s e) (fun z => hF _)).hasSum
  have he := projectJoint_test s e q hq F h
  rw [he.tsum_eq]
  exact (clockAtom_hasSum s (fun z => clockJointMass s q z * F (clipAtom s e z))
    (fun z => mul_nonneg (hn _ _ _ _) (hF (clipAtom s e z)).1) _).mp h

end
end IsingStability.Stopped

/-! ## UniqueClockWord -/
/-!
# Ambiguity of all terminal spins at retained sites

If the word fixes both terminal arrays there is no difference between
the responses. In the exceptional case the cost for a test in [0,1] is
one full word mass, regardless of the number of histories.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (s : Finset ℝ) (e : A ↪ B) (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ)
    {n : ℕ} (w : Fin n → Toss B s)

def clockExposure : ℝ := ∑ i : A, eventFlag (exteriorInfluence s p depth k (e i) w)

variable (q r : (Bool → Spin B) → ℝ) (G : (Bool → Spin A) → ℝ)
    (hq : ∀ U, 0 ≤ q U) (hr : ∀ U, 0 ≤ r U)
    (hu : ∀ U, 0 < q U → localHistory s p depth k w U)
    (hv : ∀ U, 0 < r U → localHistory s p depth k w U)

omit [Fintype B] [Fintype A] in
theorem clock_unexposed (he : ¬∃ i, exteriorInfluence s p depth k (e i) w)
    (U : Bool → Spin B) (hU : localHistory s p depth k w U) :
    (fun b => U b ∘ e) = fun b => periodicEnds s p w b ∘ e := by
  funext b i
  exact of_not_not fun h => he ⟨i,U,hU,b,h⟩

omit [Fintype A] in
include hq hu in
theorem clock_test_forced (he : ¬∃ i, exteriorInfluence s p depth k (e i) w) :
    (∑ U, q U * G (fun b => U b ∘ e)) =
      (∑ U, q U) * G (fun b => periodicEnds s p w b ∘ e) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rcases (hq U).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  · rw [clock_unexposed s e p depth k w he U (hu U h)]

include hq hr hu hv in
theorem clock_test_gap (hG : ∀ V, G V ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ U, q U = ∑ U, r U) :
    (∑ U, q U * G (fun b => U b ∘ e)) - (∑ U, r U * G (fun b => U b ∘ e)) ≤
      (∑ U, q U) * clockExposure s e p depth k w := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun U _ => hq U)
  by_cases he : ∃ i, exteriorInfluence s p depth k (e i) w
  · obtain ⟨i,hi⟩ := he
    have he' : 1 ≤ clockExposure s e p depth k w := by
      rw [clockExposure, ← show eventFlag (exteriorInfluence s p depth k (e i) w) = 1 from
        ite_eq_left hi]
      exact Finset.single_le_sum (f := fun j => eventFlag (exteriorInfluence s p depth k (e j) w))
        (fun _ _ => eventFlag_nonneg _) (Finset.mem_univ _)
    exact le_trans (sub_le_self _ (Finset.sum_nonneg fun U _ => mul_nonneg (hr U) (hG _).1))
      ((Finset.sum_le_sum fun U _ => mul_le_of_le_one_right (hq U) (hG _).2).trans
        (le_mul_of_one_le_right hn he'))
  · rw [clock_test_forced s e p depth k w q G hq hu he,
      clock_test_forced s e p depth k w r G hr hv he,hm,sub_self]
    rw [← hm]
    exact mul_nonneg hn (Finset.sum_nonneg fun _ _ => eventFlag_nonneg _)

end
end IsingStability.Stopped

/-! ## UniqueClockRisk -/
/-! # Binomial bound with one term for each retained site, allowing arbitrary depths -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B]
    (s : Finset ℝ) (e : A ↪ B) (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ)

theorem exposure_mean
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : B → Finset B) (D : ℕ) (hdeg : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (m : ℕ) (hm : ∀ i, depth (e i) + m ≤ k) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∑ u : Fin n → B, ∑ v : Fin n → ↥s, orderedClockMass B t n * cellProduct s v *
      clockExposure s e p depth k (clockEncode s (u,v))) ≤
    (Fintype.card A:ℝ) * (poissonWeight (Fintype.card B*t) n *
      speedBin D true n m (1/(Fintype.card B:ℝ))) := by
  have hr : 0 < (Fintype.card B:ℝ) := by positivity
  have hsize : (Fintype.card B:ℝ) * (1/(Fintype.card B:ℝ)) ≤ 1 := by
    rw [mul_one_div,div_self hr.ne']
  have ht' : 0 ≤ poissonWeight (Fintype.card B*t) n := by
    unfold poissonWeight
    positivity
  rw [clockEncode_average s t (clockExposure s e p depth k),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ht'
  simp only [clockExposure,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (i : A) :
      wordEvent (tossMass B s (1/(Fintype.card B:ℝ))) n
          (exteriorInfluence s p depth k (e i)) ≤
        speedBin D true n m (1/(Fintype.card B:ℝ)) := by
    refine local_escape_binomial s id (fun x {_} => exteriorInfluence s p depth k x)
      hs h1 _ (by positivity) hsize N depth D k hdeg hstep ?_ ?_ n m (e i) (hm i)
    · rintro x hx a ⟨U,hU,b,hb⟩
      exact hb (hU x hx b)
    · exact fun {_} => exterior_step s p depth k N hl
  apply (Finset.sum_le_sum (fun i _ => hh i)).trans
  simp

end
end IsingStability.Stopped

/-! ## UniqueClockCompare -/
/-! # Conditioning the test gap on the exact record -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (s : Finset ℝ) (e : A ↪ B) (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ)
    (q w : ClockJoint B s) (t : ℝ) (hp : ∀ i σ, p i σ ∈ s)
    (hq : ∀ n u m U, 0 ≤ q n u m U) (hw : ∀ n u m U, 0 ≤ w n u m U)
    (hu : ClockMarginals s t q) (hv : ClockMarginals s t w)
    (hg : ClockSupport s p depth k q) (hj : ClockSupport s p depth k w)

omit [Fintype A] [Fintype B] in
theorem clock_support_ends (hp' : ∀ i σ, p i σ ∈ s)
    (hg' : ClockSupport s p depth k q)
    (n : ℕ) (u : Fin n → B) (m : Fin n → ↥s) (U : Bool → Spin B)
    (hU : 0 < q n u m U) :
    localHistory s p depth k (clockEncode s (u,m)) U := by
  obtain ⟨v,hv',he⟩ := hg' n u m U hU
  exact (rawHistory_iff_local s p depth k hp' u v m hv' U).mp he

include hp hq hw hu hv hg hj

theorem clipLayer_gap (F : ClockAtom A s → ℝ)
    (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    clipLayer s e q F n - clipLayer s e w F n ≤
      ∑ u : Fin n → B, ∑ m : Fin n → ↥s,
        orderedClockMass B t n * cellProduct s m *
          clockExposure s e p depth k (clockEncode s (u,m)) := by
  unfold clipLayer
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have he := (clockMarginals_iff s q t).mp hu n u m
  have he' := (clockMarginals_iff s w t).mp hv n u m
  rw [← he]
  let a := clockClip s e ⟨n,u,m⟩
  exact clock_test_gap s e p depth k (clockEncode s (u,m)) (q n u m) (w n u m)
    (fun V => F ⟨a,V⟩) (hq n u m) (hw n u m)
    (clock_support_ends s p depth k q hp hg n u m)
    (clock_support_ends s p depth k w hp hj n u m)
    (fun V => hF ⟨a,V⟩) (he.trans he'.symm)

end
end IsingStability.Stopped

/-! ## UniqueClockProject -/
/-! # Diameter bound after clipping any two ambient laws with legal histories -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]

theorem projectJoint_tv (s : Finset ℝ) (e : A ↪ B) (p : B → Spin B → ℝ)
    (depth : B → ℕ) (k : ℕ) (q w : ClockJoint B s) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i σ, p i σ ∈ s)
    (hq : ∀ n u m U, 0 ≤ q n u m U) (hw : ∀ n u m U, 0 ≤ w n u m U)
    (hu : ClockMarginals s t q) (hv : ClockMarginals s t w)
    (hg : ClockSupport s p depth k q) (hj : ClockSupport s p depth k w)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : B → Finset B) (D : ℕ) (hD : 0 < D) (hdeg : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (m : ℕ) (hm : 1 ≤ m) (hm' : ∀ i, depth (e i) + m ≤ k) :
    clockTV s (projectJoint s e q) (projectJoint s e w) ≤
      (Fintype.card A:ℝ) * (((D:ℝ)*t)^m / (m.factorial:ℝ) / (D:ℝ)) := by
  obtain ⟨x⟩ := ‹Nonempty A›
  have : Nonempty B := ⟨e x⟩
  have hn := projectJoint_nonneg s e q hq
  have ho := projectJoint_nonneg s e w hw
  have hsum := clockJointMass_one x hs h1 hn (projectJoint_marginals s e q hs h1 hq hu)
  have hsum' := clockJointMass_one x hs h1 ho (projectJoint_marginals s e w hs h1 hw hv)
  apply clockTV_test hsum hsum' hn ho
  intro F hF
  have ha := clipLayer_sum s e q F (clockJointMass_summable s q hs h1 hq hu) hq hF
  have hb := clipLayer_sum s e w F (clockJointMass_summable s w hs h1 hw hv) hw hF
  have hr : 0 < (Fintype.card B:ℝ) := by positivity
  refine hasSum_le ?_ (ha.sub hb)
    ((poisson_moment D m hm hD (Fintype.card B) t hr).mul_left (Fintype.card A:ℝ))
  intro n
  exact (clipLayer_gap s e p depth k q w t hp hq hw hu hv hg hj F hF n).trans
    (exposure_mean s e p depth k hs h1 N D hdeg hstep hl m hm' t ht n)

end
end IsingStability.Stopped

/-! ## UniqueClockCube -/
/-!
# A uniform quantitative bound for a fixed retained cube

The inner cube is a torus chart of side 2R+3. Its corners have graph
depth d(R+1), which determines the minimum buffer to the outer frontier.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d R S : ℕ} {J h β t y z : ℝ}
    {q w : ClockJoint (ClockCube d S) (clockBins d J h β)}

def clockTail (d R m : ℕ) (T : ℝ) : ℝ :=
  (↑((2*R+3)^d : ℕ) : ℝ) * (speedTerm d m T / ↑(2*d : ℕ))

theorem clockTail_nonneg (d R m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ clockTail d R m T :=
  mul_nonneg (by positivity) (div_nonneg (speedTerm_nonneg _ _ _ hT) (by positivity))

theorem clockTail_mono (d R m : ℕ) {T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    clockTail d R m t ≤ clockTail d R m T :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (speedTerm_time_mono _ _ ht hT) (by positivity)) (by positivity)

theorem clockTail_tendsto (d R : ℕ) (T : ℝ) :
    Tendsto (fun m => clockTail d R m T) atTop (𝓝 0) := by
  have hs := ((speedTerm_tendsto_zero d T).div_const (↑(2*d : ℕ) : ℝ)).const_mul
    (↑((2*R+3)^d : ℕ) : ℝ)
  rwa [zero_div,mul_zero] at hs

theorem clockInclude_depth_bound (hRS : R ≤ S) (i : ClockCube d R) :
    torusDepth (clockCentre d S) (clockInclude d hRS i) ≤ d*(R+1) := by
  rw [clockInclude_depth]
  exact (torus_depth_le_diameter _ _).trans (Nat.mul_le_mul_left _ (by omega))

theorem cube_project_tv (hd : 0 < d) (ht : 0 ≤ t) (hRS : R ≤ S)
    (hq : CubeWitness d S J h β t y q) (hw : CubeWitness d S J h β t z w)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ S+1) :
    clockTV _ (projectJoint _ (clockInclude d hRS) q)
      (projectJoint _ (clockInclude d hRS) w) ≤ clockTail d R m t := by
  have : Nonempty (ClockCube d R) := ⟨clockCentre d R⟩
  have he : Fintype.card (ClockCube d R) = (2*R+3)^d := torusSite_card _ _
  rw [clockTail,← he]
  refine projectJoint_tv _ _ _ _ _ _ _ t ht (clockBins_mem J h β)
    hq.1 hw.1 hq.2.1 hw.2.1 hq.2.2.1 hw.2.2.1
    (clockBins_bounds d J h β) (heatThresholds_one _) torusNbr (2*d) (by positivity)
    (fun i => (torusNbr_card (by omega) i).le) (torusDepth_step _) ?_ m hm ?_
  · intro i σ τ ha
    have hs : (∑ j ∈ torusNbr i, spinSign (σ j)) = ∑ j ∈ torusNbr i, spinSign (τ j) :=
      Finset.sum_congr rfl fun j hj => congrArg spinSign (ha j hj)
    simp only [torusProb,graphField,hs]
  · intro i
    exact (Nat.add_le_add_right (clockInclude_depth_bound hRS i) m).trans hbuf

theorem cube_project_tv_explicit (hd : 0 < d) (ht : 0 ≤ t) (hRS : R ≤ S)
    (hq : CubeWitness d S J h β t y q) (hw : CubeWitness d S J h β t z w)
    (hbuf : d*(R+1) ≤ S) :
    let n := S-d*(R+1)
    clockTV _ (projectJoint _ (clockInclude d hRS) q)
      (projectJoint _ (clockInclude d hRS) w) ≤
        (2*(R:ℝ)+3)^d * ((2*(d:ℝ))^n * t^(n+1) / ((n+1).factorial:ℝ)) := by
  intro n
  apply (cube_project_tv hd ht hRS hq hw (n+1) (Nat.succ_pos _) (by dsimp [n]; omega)).trans_eq
  unfold clockTail speedTerm
  push_cast
  rw [mul_pow,pow_succ (2*(d:ℝ))]
  field_simp

end
end IsingStability.Stopped

/-! ## UniqueClockDiameter -/
/-! # The total variation diameter shrinks uniformly on bounded time intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

/-- Vary the two legal ambient laws independently. Their centre values
are unrestricted. Adjoining zero sets the diameter of an empty family
to zero and covers S < R without an artificial extension operator. -/
def clockDistances (d R : ℕ) (J h β t : ℝ) (S : ℕ) : Set ℝ :=
  insert 0 {a | ∃ (hRS : R ≤ S) (q w : ClockJoint (ClockCube d S) (clockBins d J h β))
    (y z : ℝ), CubeWitness d S J h β t y q ∧ CubeWitness d S J h β t z w ∧
      clockTV _ (projectJoint _ (clockInclude d hRS) q)
        (projectJoint _ (clockInclude d hRS) w) = a}

def clockDiameter (d R : ℕ) (J h β t : ℝ) (S : ℕ) : ℝ :=
  sSup (clockDistances d R J h β t S)

theorem clockTV_le_one {A : Type} {s : Finset ℝ} {q w : ClockJoint A s}
    (hq : HasSum (clockJointMass s q) 1) (hw : HasSum (clockJointMass s w) 1)
    (hn : ∀ n u m U, 0 ≤ q n u m U) (ho : ∀ n u m U, 0 ≤ w n u m U) :
    clockTV s q w ≤ 1 := by
  apply clockTV_test hq hw hn ho
  intro F hF
  apply le_trans (sub_le_self _ (tsum_nonneg fun z => mul_nonneg (ho _ _ _ _) (hF z).1))
  exact hasSum_le (fun z => mul_le_of_le_one_right (hn _ _ _ _) (hF z).2)
    (clock_test_sum hq.summable hn F hF).hasSum hq

variable {d R S : ℕ} {J h β t T y z : ℝ}
    {q w : ClockJoint (ClockCube d S) (clockBins d J h β)}

theorem CubeWitness.mass_one (hq : CubeWitness d S J h β t y q) :
    HasSum (clockJointMass _ q) 1 :=
  clockJointMass_one (clockCentre d S) (clockBins_bounds d J h β)
    (heatThresholds_one _) hq.1 hq.2.1

theorem clockDistances_bdd (d R : ℕ) (J h β t : ℝ) (S : ℕ) :
    BddAbove (clockDistances d R J h β t S) := by
  refine ⟨1,fun a ha => ?_⟩
  rcases ha with rfl | ⟨hRS,q,w,y,z,hq,hw,rfl⟩
  · exact zero_le_one
  · have hq' := hq.project hRS
    have hw' := hw.project hRS
    exact clockTV_le_one hq'.mass_one hw'.mass_one hq'.1 hw'.1

theorem clockDiameter_nonneg (d R : ℕ) (J h β t : ℝ) (S : ℕ) :
    0 ≤ clockDiameter d R J h β t S :=
  le_csSup (clockDistances_bdd _ _ _ _ _ _ _) (Set.mem_insert _ _)

theorem cube_project_le_diameter (hRS : R ≤ S)
    (hq : CubeWitness d S J h β t y q) (hw : CubeWitness d S J h β t z w) :
    clockTV _ (projectJoint _ (clockInclude d hRS) q)
      (projectJoint _ (clockInclude d hRS) w) ≤ clockDiameter d R J h β t S :=
  le_csSup (clockDistances_bdd _ _ _ _ _ _ _) (Or.inr ⟨hRS,q,w,y,z,hq,hw,rfl⟩)

theorem clockDiameter_bound (hd : 0 < d) (R : ℕ) (J h β : ℝ) (ht : 0 ≤ t)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ S+1) :
    clockDiameter d R J h β t S ≤ clockTail d R m t := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  intro a ha
  rcases ha with rfl | ⟨hRS,q,w,y,z,hq,hw,rfl⟩
  · exact clockTail_nonneg _ _ _ ht
  · exact cube_project_tv hd ht hRS hq hw m hm hbuf

theorem clockDiameter_uniform (hd : 0 < d) (R : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S, N ≤ S → ∀ J h β t : ℝ, 0 ≤ t → t ≤ T →
      clockDiameter d R J h β t S < ε := by
  obtain ⟨m,hm,hδ⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((clockTail_tendsto d R T).eventually (gt_mem_nhds hε))).exists
  exact ⟨d*(R+1)+m,fun _ hS J h β _ ht hT =>
    (clockDiameter_bound hd R J h β ht m hm (Nat.le_succ_of_le hS)).trans_lt
      ((clockTail_mono d R m ht hT).trans_lt hδ)⟩

theorem clockDiameter_tendsto (hd : 0 < d) (R : ℕ) (J h β t : ℝ) (ht : 0 ≤ t) :
    Tendsto (clockDiameter d R J h β t) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := clockDiameter_uniform hd R t hε
  refine ⟨N,fun S hS => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (clockDiameter_nonneg _ _ _ _ _ _ _)]
  exact hN S hS J h β t ht le_rfl

end
end IsingStability.Stopped

/-! ## UniqueClockUnique -/
/-!
# Fixed-time uniqueness of the entire compatible family

The result compares all terminal spins, their correlation with the
clock record, and the centre observable. No inter-time law is assumed.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} {J h β t y z : ℝ} {q w : CubeLaws d J h β}

theorem compatible_clock_eq (hd : 0 < d) (ht : 0 ≤ t)
    (hq : CompatibleCubes d J h β t y q) (hw : CompatibleCubes d J h β t z w) :
    q = w := by
  funext R
  have hb : ∀ᶠ S in atTop, clockTV _ (q R) (w R) ≤ clockDiameter d R J h β t S := by
    filter_upwards [eventually_ge_atTop R] with S hRS
    have ha := cube_project_le_diameter hRS (hq.1 S) (hw.1 S)
    rwa [hq.2 R S hRS,hw.2 R S hRS] at ha
  exact (clockTV_zero (hq.1 R).summable (hw.1 R).summable).mp
    (le_antisymm (ge_of_tendsto (clockDiameter_tendsto hd R J h β t ht) hb)
      (clockTV_nonneg _ _))

theorem compatible_clock_joint_unique (hd : 0 < d) (ht : 0 ≤ t)
    (hq : CompatibleCubes d J h β t y q) (hw : CompatibleCubes d J h β t z w) :
    y = z ∧ q = w := by
  have he := compatible_clock_eq hd ht hq hw
  subst w
  exact ⟨(hq.1 0).2.2.2.unique (hw.1 0).2.2.2,rfl⟩

theorem uInfinity_compatible_unique (hd : 0 < d) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    ∃! q, CompatibleCubes d J h β t (uInfinity d J h β t) q := by
  obtain ⟨Q,hQ⟩ := uInfinity_compatible hd J h β hJ hβ t ht
  exact ⟨Q,hQ,fun _ hq => compatible_clock_eq hd ht hq hQ⟩

theorem compatible_clock_value (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) (hq : CompatibleCubes d J h β t y q) :
    y = uInfinity d J h β t := by
  obtain ⟨Q,hQ⟩ := uInfinity_compatible hd J h β hJ hβ t ht
  exact (compatible_clock_joint_unique hd ht hq hQ).1

theorem fixed_time_compatible_iff (hd : 0 < d) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) (y : ℝ) :
    (∃! q, CompatibleCubes d J h β t y q) ↔ y = uInfinity d J h β t := by
  refine ⟨fun ⟨_,hq,_⟩ => compatible_clock_value hd hJ hβ ht hq,?_⟩
  rintro rfl
  exact uInfinity_compatible_unique hd J h β hJ hβ t ht

end
end IsingStability.Stopped

/-! ## UniqueClockExistence -/
/-!
# Existence from nested intervals without monotonicity of the spin system

The common centre value is defined purely by the lower cylinder endpoints.
For general signs it is a probability of disagreement, with no claim about
the signed magnetization contrast. Attractiveness permits that identification.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

def clockCentreValue (d : ℕ) (J h β t : ℝ) : ℝ :=
  sSup (Set.range (finiteGraphic d J h β false t))

theorem clock_endpoints_cross (d : ℕ) (J h β t : ℝ) (ht : 0 ≤ t) (R S : ℕ) :
    finiteGraphic d J h β false t R ≤ finiteGraphic d J h β true t S := by
  let T := max R S
  let x := clockCentre d T
  let p := torusProb (d := d) (b := 2*T+3) J h β
  have hs := heatThresholds_bounds p (torusProb_mem J h β)
  have h1 := heatThresholds_one p
  have hw := cylinder_window _ p (torusDepth x) (T+1) x hs h1 false t ht
  have he := (markedWindow_between _ p (torusDepth x) (T+1) x hs h1 t _ ht hw).2
  exact (finiteGraphic_nested d J h β t ht (le_max_left R S)).1.trans
    (he.trans (finiteGraphic_nested d J h β t ht (le_max_right R S)).2)

theorem clockCentreValue_mem (d : ℕ) (J h β t : ℝ) (ht : 0 ≤ t) (R : ℕ) :
    clockCentreValue d J h β t ∈ Set.Icc (finiteGraphic d J h β false t R)
      (finiteGraphic d J h β true t R) := by
  have hu : finiteGraphic d J h β true t R ∈
      upperBounds (Set.range (finiteGraphic d J h β false t)) := by
    rintro _ ⟨S,rfl⟩
    exact clock_endpoints_cross d J h β t ht S R
  exact ⟨le_csSup ⟨_,hu⟩ (Set.mem_range_self R), csSup_le (Set.range_nonempty _) hu⟩

theorem clockCentreValue_compatible (d : ℕ) (J h β t : ℝ) (ht : 0 ≤ t) :
    ∃ q, CompatibleCubes d J h β t (clockCentreValue d J h β t) q := by
  apply compatible_of_separate
  intro R _
  apply (cubeWitness_iff d R J h β t _).mpr
  exact (siteClockWindow_iff_between _ _ _ _ _ (heatThresholds_mem _)
    (heatThresholds_bounds _ (torusProb_mem J h β)) (heatThresholds_one _) t _ ht).mpr
    (clockCentreValue_mem d J h β t ht R)

theorem clock_coupled_pair_unique {d : ℕ} (hd : 0 < d) (J h β t : ℝ) (ht : 0 ≤ t) :
    ∃! a : ℝ × CubeLaws d J h β, CompatibleCubes d J h β t a.1 a.2 := by
  obtain ⟨q,hq⟩ := clockCentreValue_compatible d J h β t ht
  refine ⟨⟨_,q⟩,hq,fun _ hw => ?_⟩
  have he := compatible_clock_joint_unique hd ht hw hq
  exact Prod.ext he.1 he.2

theorem clockCentreValue_eq_limit {d : ℕ} (hd : 0 < d) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    clockCentreValue d J h β t = uInfinity d J h β t := by
  obtain ⟨_,hq⟩ := clockCentreValue_compatible d J h β t ht
  exact compatible_clock_value hd hJ hβ ht hq

end
end IsingStability.Stopped

/-! ## UniqueClockExtension -/
/-!
# Which inner laws extend?

Liftability at unbounded radii characterizes the unique compatible
marginal. The lifts need not be chosen consistently with one another.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d R S : ℕ} {J h β t y z : ℝ} {q : CubeLaws d J h β}
    {w : ClockJoint (ClockCube d S) (clockBins d J h β)}

theorem CompatibleCubes.tv_le (hq : CompatibleCubes d J h β t y q)
    (hRS : R ≤ S) (hw : CubeWitness d S J h β t z w) :
    clockTV _ (projectJoint _ (clockInclude d hRS) w) (q R) ≤ clockDiameter d R J h β t S := by
  have he := cube_project_le_diameter hRS hw (hq.1 S)
  rwa [hq.2 R S hRS] at he

theorem projected_law_tendsto (hd : 0 < d) (ht : 0 ≤ t) (hq : CompatibleCubes d J h β t y q)
    (R : ℕ) (Q : CubeLaws d J h β) (hQ : ∀ S, ∃ a, CubeWitness d S J h β t a (Q S)) :
    Tendsto (fun n => clockTV _ (projectJoint _
      (clockInclude d (Nat.le_add_right R n)) (Q (R+n))) (q R)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => clockTV_nonneg _ _)
    (fun n => hq.tv_le _ (hQ (R+n)).choose_spec)
  exact (clockDiameter_tendsto hd R J h β t ht).comp
    (tendsto_atTop_mono (fun n => show n ≤ R+n by omega) tendsto_id)

def UnboundedClockLifts (d R : ℕ) (J h β t : ℝ)
    (v : ClockJoint (ClockCube d R) (clockBins d J h β)) : Prop :=
  ∀ N : ℕ, ∃ S : ℕ, N ≤ S ∧ ∃ (hRS : R ≤ S) (a : ℝ)
    (Q : ClockJoint (ClockCube d S) (clockBins d J h β)),
    CubeWitness d S J h β t a Q ∧ projectJoint _ (clockInclude d hRS) Q = v

theorem unbounded_clock_lifts_iff (hd : 0 < d) (ht : 0 ≤ t)
    (hq : CompatibleCubes d J h β t y q) (R : ℕ)
    (v : ClockJoint (ClockCube d R) (clockBins d J h β)) :
    UnboundedClockLifts d R J h β t v ↔ v = q R := by
  constructor
  · intro hv
    have hs : Summable (clockJointMass _ v) := by
      obtain ⟨S,_,hRS,a,Q,hQ,rfl⟩ := hv 0
      exact (hQ.project hRS).summable
    apply (clockTV_zero hs (hq.1 R).summable).mp
    apply le_antisymm _ (clockTV_nonneg _ _)
    by_contra! he
    obtain ⟨N,hN⟩ := clockDiameter_uniform hd R t he
    obtain ⟨S,hS,hRS,a,Q,hQ,hp⟩ := hv N
    have ha := (hq.tv_le hRS hQ).trans_lt (hN S hS J h β t ht le_rfl)
    rw [hp] at ha
    exact lt_irrefl _ ha
  · rintro rfl N
    exact ⟨max N R,le_max_left _ _,le_max_right _ _,y,q _,hq.1 _,hq.2 _ _ _⟩

end
end IsingStability.Stopped
