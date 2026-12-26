import IncrementRisk

/-! # Characterize spin histories by local updates, consistency and the clock marginal -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


abbrev Paths (Ω : Type) (d : ℕ) (J h β : ℝ) :=
  ∀ R : ℕ, Ω → Span → Shot d J h β R

structure HeatLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Paths Ω d J h β) : Prop where
  legal : ∀ U x, ∀ᵐ t ∂μ, followsHeat (P U t x)
  clip : ∀ {R U} (hr : R ≤ U) (x : Span), ∀ᵐ t ∂μ,
    P R t x = clipAtom _ (clockInclude d hr) (P U t x)
  words : ∀ R (x : Span) (F : Record d J h β R → Prop),
    μ {t | F (P R t x).1} = ENNReal.ofReal (pushMass F (clockRecordWeight _ x.val) True)

theorem on_support {Ω A : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Countable A]
    (X : Ω → A) (p : A → ℝ) (F : A → Prop)
    (law : ∀ a, μ {t | X t = a} = ENNReal.ofReal (p a))
    (ok : ∀ a, 0 < p a → F a) : ∀ᵐ t ∂μ, F (X t) := by
  have h : ∀ᵐ t ∂μ, ∀ a, X t = a → F a := by
    rw [ae_all_iff]
    intro a
    by_cases ha : 0 < p a
    · exact Eventually.of_forall fun _ _ => ok _ ha
    rw [ae_iff]
    exact measure_mono_null (fun t ht => by
      by_contra hn
      exact ht (fun h => (hn h).elim)) ((law a).trans (ENNReal.ofReal_of_nonpos (le_of_not_gt ha)))
  filter_upwards [h] with t ht
  exact ht _ rfl

theorem atom_test {Ω A : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Countable A]
    (X : Ω → A) (p : A → ℝ) (hn : 0 ≤ p) (hs : Summable p)
    (law : ∀ a, MeasurableSet {t | X t = a} ∧ μ {t | X t = a} = ENNReal.ofReal (p a))
    (F : A → Prop) :
    μ {t | F (X t)} = ENNReal.ofReal (pushMass F p True) := by
  let E (i : {a // F a = True}) := {t | X t = i.val}
  have he : {t | F (X t)} = ⋃ i, E i := by
    ext t
    refine ⟨fun ht => Set.mem_iUnion.mpr ⟨⟨_,eq_true ht⟩,rfl⟩,fun ht => ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    change F (X t)
    rw [show X t = i.val from hi]
    exact of_eq_true i.property
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (Subtype.ext (Eq.trans (Eq.symm hi) hj))
  rw [he,measure_iUnion hd (fun i => (law i.val).1),pushMass,ENNReal.ofReal_tsum_of_nonneg
    (f := fun i : {a // F a = True} => p i.val) (fun i => hn i.val) (hs.subtype _)]
  exact tsum_congr fun i => (law i.val).2

end ClockGrid
end
end IsingStability.Stopped

/-! # The seed process satisfies the local history and word conditions -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


namespace Schedule
variable (S : Schedule d J h β)

theorem heat_law (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    HeatLaw seedLaw S.cube where
  legal U x := by
    obtain ⟨Q,hQ,hl⟩ := S.cube_marginal hd hJ hb x
    refine on_support (fun t => S.cube U t x) (clockJointMass _ (Q U)) _
      (fun z => (hl U z).2) ?_
    rintro ⟨⟨n,u,m⟩,W⟩ he
    exact clock_support_ends _ _ _ _ (Q U) (clockBins_mem J h β)
      (hQ.1 U).2.2.1 n u m W he
  clip hr x := Eventually.of_forall fun t => S.cube_restrict hr t x
  words R x F := by
    obtain ⟨Q,hQ,hl⟩ := S.cube_marginal hd hJ hb x
    have hw := (hQ.1 R).summable
    have he := (clockRecord_marginal _ _ x.val hw).mp (hQ.1 R).2.1
    rw [← he,pushMass_trans _ _ _ hw]
    exact atom_test _ _ (fun z => (hQ.1 R).1 _ _ _ _) hw (hl R) (F ∘ Sigma.fst)

end Schedule

end ClockGrid
end
end IsingStability.Stopped

/-! # The clock error dominates every mismatch on a common probability space -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}

theorem HeatLaw.prediction (hp : HeatLaw μ P) {U : ℕ} (hr : R ≤ U) (x : Span) :
    ∀ᵐ t ∂μ, ¬reach hr (P U t x).1 → P R t x = predict hr (P U t x).1 := by
  filter_upwards [hp.clip hr x,hp.legal U x] with t hc hl
  exact fun h => hc.trans (predict_correct hr hl h)

theorem HeatLaw.risk (hp : HeatLaw μ P) (hd : 0 < d) {U : ℕ} (hr : R ≤ U)
    (x : Span) (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1) :
    μ {t | reach hr (P U t x).1} ≤ ENNReal.ofReal (clockTail d R m x.val) := by
  rw [hp.words]
  exact ENNReal.ofReal_le_ofReal (reach_bound hd J h β hr m hm hbuf x)

theorem HeatLaw.forced (hp : HeatLaw μ P) (hd : 0 < d) (R : ℕ) (x : Span) :
    ∀ᵐ t ∂μ, ∃ (U : ℕ) (hr : R ≤ U), ¬reach hr (P U t x).1 := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  have ht := ENNReal.tendsto_ofReal (clockTail_tendsto d R x.val)
  rw [ENNReal.ofReal_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with m hm
  let U := R + d*(R+1) + m
  have hr : R ≤ U := by unfold U; omega
  apply le_trans _ (hp.risk hd hr x m hm (by unfold U; omega))
  exact measure_mono fun t ht => of_not_not fun hn => ht ⟨U,hr,hn⟩

theorem HeatLaw.same_at {T : Paths Ω d J h β} (hp : HeatLaw μ P)
    (hq : HeatLaw μ T) (hd : 0 < d) (R : ℕ) (x : Span)
    (hw : ∀ U, ∀ᵐ t ∂μ, (P U t x).1 = (T U t x).1) :
    ∀ᵐ t ∂μ, P R t x = T R t x := by
  have h : ∀ᵐ t ∂μ, ∀ U, ∀ hr : R ≤ U, P R t x = clipAtom _ (clockInclude d hr) (P U t x) ∧
      T R t x = clipAtom _ (clockInclude d hr) (T U t x) ∧
      followsHeat (P U t x) ∧ followsHeat (T U t x) ∧ (P U t x).1 = (T U t x).1 := by
    rw [ae_all_iff]
    intro U
    rw [ae_all_iff]
    intro hr
    filter_upwards [hp.clip hr x,hq.clip hr x,hp.legal U x,hq.legal U x,hw U] with t a b c e g
    exact ⟨a,b,c,e,g⟩
  filter_upwards [hp.forced hd R x,h] with t hf ht
  obtain ⟨U,hr,hu⟩ := hf
  obtain ⟨ha,hb,hc,he,hg⟩ := ht U hr
  have hv : ¬reach hr (T U t x).1 := hg ▸ hu
  rw [ha,hb,predict_correct hr hc hu,predict_correct hr he hv,hg]

end ClockGrid
end
end IsingStability.Stopped

/-! # Pass from laws of clock prefixes to laws of joint spin observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}

/-- An equality of distributions involving clock records only, on possibly different spaces. -/
def SameClocks (μ : Measure Ω) (P : Paths Ω d J h β) (ν : Measure Ω') (Q : Paths Ω' d J h β) :=
  ∀ (U : ℕ) (I : Type) [Fintype I] (x : I → Span) (f : (I → Record d J h β U) → Prop),
    μ {t | f (fun i => (P U t (x i)).1)} = ν {t | f (fun i => (Q U t (x i)).1)}

theorem SameClocks.symm (h : SameClocks μ P ν Q) : SameClocks ν Q μ P :=
  fun U I _ x f => (h U I x f).symm

variable {I : Type} [Fintype I]

def screen {U : ℕ} (hr : R ≤ U) (f : (I → Shot d J h β R) → Prop)
    (w : I → Record d J h β U) := (∀ i, ¬reach hr (w i)) ∧ f (fun i => predict hr (w i))

theorem HeatLaw.screened (hp : HeatLaw μ P) {U : ℕ} (hr : R ≤ U)
    (x : I → Span) (f : (I → Shot d J h β R) → Prop) :
    μ {t | screen hr f (fun i => (P U t (x i)).1)} =
    μ {t | (∀ i, ¬reach hr (P U t (x i)).1) ∧ f (fun i => P R t (x i))} := by
  have h : ∀ᵐ t ∂μ, ∀ i, ¬reach hr (P U t (x i)).1 →
      P R t (x i) = predict hr (P U t (x i)).1 :=
    ae_all_iff.mpr fun i => hp.prediction hr _
  apply measure_congr
  filter_upwards [h] with t ht
  exact and_congr_right fun he => (congrArg f (funext fun i => ht i (he i))).symm.to_iff

theorem HeatLaw.screen_cost (hp : HeatLaw μ P) (hd : 0 < d) {U : ℕ} (hr : R ≤ U)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : d*(R+1)+m ≤ U+1)
    (x : I → Span) (f : (I → Shot d J h β R) → Prop) :
    μ {t | f (fun i => P R t (x i))} ≤
      μ {t | screen hr f (fun i => (P U t (x i)).1)} +
        ∑ i, ENNReal.ofReal (clockTail d R m (x i).val) := by
  rw [hp.screened]
  let A (i : I) := {t | reach hr (P U t (x i)).1}
  have hA := (measure_iUnion_fintype_le μ A).trans
    (Finset.sum_le_sum fun i _ => hp.risk hd hr (x i) m hm hbuf)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl hA))
  intro t ht
  by_cases he : ∀ i, ¬reach hr (P U t (x i)).1
  · exact Or.inl ⟨he,ht⟩
  push Not at he
  exact Or.inr (Set.mem_iUnion.mpr he)

end ClockGrid
end
end IsingStability.Stopped

/-! # Indistinguishability on a common clock space via rational observations -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}

def RightLocal (μ : Measure Ω) (P : Paths Ω d J h β) : Prop :=
  ∀ᵐ t ∂μ, ∀ R x, ∃ r : ℝ, x.val < r ∧
    ∀ y : Span, x.val ≤ y.val → y.val < r → P R t y = P R t x

theorem Schedule.right_local (S : Schedule d J h β) : RightLocal seedLaw S.cube :=
  Eventually.of_forall fun t R x => S.cube_right R t x

theorem HeatLaw.indistinguishable {T : Paths Ω d J h β} (hp : HeatLaw μ P)
    (hq : HeatLaw μ T) (hd : 0 < d) (hr : RightLocal μ P) (hs : RightLocal μ T)
    (hw : ∀ U q, ∀ᵐ t ∂μ, (P U t (asSpan q)).1 = (T U t (asSpan q)).1) :
    ∀ᵐ t ∂μ, ∀ R x, P R t x = T R t x := by
  have ha : ∀ᵐ t ∂μ, ∀ R q, P R t (asSpan q) = T R t (asSpan q) := by
    rw [ae_all_iff]
    intro R
    rw [ae_all_iff]
    exact fun q => hp.same_at hq hd R _ (fun U => hw U q)
  filter_upwards [ha,hr,hs] with t ht hp' hq'
  intro R x
  obtain ⟨r,hr',he⟩ := hp' R x
  obtain ⟨s,hs',hf⟩ := hq' R x
  obtain ⟨q,hq,hq''⟩ := between_times x.property (lt_min hr' hs')
  obtain ⟨hq1,hq2⟩ := lt_min_iff.mp hq''
  exact (he (asSpan q) hq.le hq1).symm.trans ((ht R q).trans (hf (asSpan q) hq.le hq2))

end ClockGrid
end
end IsingStability.Stopped

/-! # Equality of finite-dimensional distributions on different probability spaces -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}

variable {I : Type} [Fintype I]

theorem HeatLaw.cylinder_le (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (hd : 0 < d)
    (hw : SameClocks μ P ν Q) (R : ℕ) (x : I → Span) (f : (I → Shot d J h β R) → Prop) :
    μ {t | f (fun i => P R t (x i))} ≤ ν {t | f (fun i => Q R t (x i))} := by
  let A := {t | f (fun i => Q R t (x i))}
  have ht : Tendsto (fun m => ν A + ∑ i, ENNReal.ofReal (clockTail d R m (x i).val))
      atTop (𝓝 (ν A)) := by
    have hu := tendsto_finsetSum (Finset.univ : Finset I)
      (fun i _ => ENNReal.tendsto_ofReal (clockTail_tendsto d R (x i).val))
    simpa using (tendsto_const_nhds (x := ν A)).add hu
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with m hm
  let U := R+d*(R+1)+m
  have hr : R ≤ U := by unfold U; omega
  have h := hp.screen_cost hd hr m hm (by unfold U; omega) x f
  rw [hw U I x (screen hr f),hq.screened] at h
  exact h.trans (add_le_add (measure_mono fun _ hx => hx.2) le_rfl)

theorem HeatLaw.cylinder_eq (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (hd : 0 < d)
    (hw : SameClocks μ P ν Q) (R : ℕ) (x : I → Span) (f : (I → Shot d J h β R) → Prop) :
    μ {t | f (fun i => P R t (x i))} = ν {t | f (fun i => Q R t (x i))} :=
  le_antisymm (hp.cylinder_le hq hd hw R x f) (hq.cylinder_le hp hd hw.symm R x f)

theorem HeatLaw.joint_eq (hp : HeatLaw μ P) (hq : HeatLaw ν Q) (hd : 0 < d)
    (hw : SameClocks μ P ν Q) (r : I → ℕ) (x : I → Span)
    (f : (∀ i, Shot d J h β (r i)) → Prop) :
    μ {t | f (fun i => P (r i) t (x i))} = ν {t | f (fun i => Q (r i) t (x i))} := by
  let U := Finset.univ.sup r
  have hr : ∀ i, r i ≤ U := fun i => Finset.le_sup (Finset.mem_univ _)
  let g (z : I → Shot d J h β U) := f (fun i => clipAtom _ (clockInclude d (hr i)) (z i))
  refine Eq.trans ?_ ((hp.cylinder_eq hq hd hw U x g).trans ?_)
  · apply measure_congr
    filter_upwards [ae_all_iff.mpr fun i => hp.clip (hr i) (x i)] with t ht
    exact (congrArg f (funext ht)).to_iff
  · symm
    apply measure_congr
    filter_upwards [ae_all_iff.mpr fun i => hq.clip (hr i) (x i)] with t ht
    exact (congrArg f (funext ht)).to_iff

end ClockGrid
end
end IsingStability.Stopped

/-! # Finite partitions recover cumulative records from disjoint increments -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


open scoped Classical
abbrev CutPair := Span × Span

def pieces : List Span → Finset CutPair
  | [] => ∅
  | b::l => insert (top l,b) (pieces l)

theorem piece_order {l : List Span} (hl : valid l) {p : CutPair} (h : p ∈ pieces l) :
    p.1 < p.2 ∧ p.2 ≤ top l := by
  induction l with
  | nil => simp [pieces] at h
  | cons a l ih =>
    rcases Finset.mem_insert.mp h with rfl|ht
    · exact ⟨hl.2,le_rfl⟩
    have he := ih hl.1 ht
    exact ⟨he.1,he.2.trans (le_of_lt hl.2)⟩

theorem piece_disjoint {l : List Span} (hl : valid l) :
    Separated Prod.fst Prod.snd (pieces l) := by
  induction l with
  | nil => simp [pieces,Separated]
  | cons b l ih =>
    have hn (p : CutPair) (hp : p ∈ pieces l) :
        Disjoint (Set.Ioc p.1 p.2) (Set.Ioc (top l) b) :=
      Set.disjoint_left.mpr fun _ ht hb => (not_lt.mpr (ht.2.trans (piece_order hl.1 hp).2)) hb.1
    intro p hp q hq he
    rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
    · exact (he rfl).elim
    · exact (hn _ hq).symm
    · exact hn _ hp
    exact ih hl.1 hp hq he

variable {A : Type} {s : Finset ℝ}

def partWord (f : Span → ClockRecord A s) (p : CutPair) := suffix (f p.1) (f p.2)

def Coherent (f : Span → ClockRecord A s) (l : List Span) : Prop :=
  f origin = clockEmpty s ∧ ∀ p ∈ pieces l, clockConcat s (f p.1) (partWord f p) = f p.2

theorem read_pieces {l : List Span} {x : Span} (hx : seen x l) :
    ∃ g : (↥(pieces l) → ClockRecord A s) → ClockRecord A s,
      ∀ f, Coherent f l → g (fun p => partWord f p.val) = f x := by
  induction l generalizing x with
  | nil => exact ⟨fun _ => clockEmpty s,fun f hf => by rw [show x = origin from hx,hf.1]⟩
  | cons b l ih =>
    let old (p : ↥(pieces l)) : ↥(pieces (b::l)) := ⟨p.val,Finset.mem_insert_of_mem p.property⟩
    have hc (f : Span → ClockRecord A s) (h : Coherent f (b::l)) : Coherent f l :=
      ⟨h.1,fun p hp => h.2 p (Finset.mem_insert_of_mem hp)⟩
    rcases (show x = b ∨ seen x l from hx) with rfl|hx
    · obtain ⟨g,hg⟩ := ih (seen_top l)
      let p : ↥(pieces (x::l)) := ⟨(top l,x),Finset.mem_insert_self _ _⟩
      refine ⟨fun w => clockConcat s (g (w ∘ old)) (w p),fun f hf => ?_⟩
      exact (congrArg (fun w => clockConcat s w (partWord f p.val))
        (hg f (hc f hf))).trans (hf.2 _ p.property)
    obtain ⟨g,hg⟩ := ih hx
    exact ⟨fun w => g (w ∘ old),fun f hf => hg f (hc f hf)⟩

end ClockGrid
end
end IsingStability.Stopped

/-! # Events of finite ordered cuts determine every clock-prefix cylinder -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}

variable {l : List Span}

def piecesWeight (l : List Span) (w : ↥(pieces l) → Record d J h β R) :=
  ∏ p, ENNReal.ofReal (clockRecordWeight _ (p.val.2.val-p.val.1.val) (w p))

def piecesRead (P : Paths Ω d J h β) (R : ℕ) (l : List Span) (t : Ω)
    (p : ↥(pieces l)) := partWord (fun x => (P R t x).1) p.val

/-- The hypotheses involve only ordered marked records, never spin distributions. -/
structure PoissonSlices (μ : Measure Ω) (P : Paths Ω d J h β) : Prop where
  joined : ∀ R l, valid l → ∀ᵐ t ∂μ, Coherent (fun x => (P R t x).1) l
  increments : ∀ R l, valid l → ∀ w,
    MeasurableSet {t | piecesRead P R l t = w} ∧
      μ {t | piecesRead P R l t = w} = piecesWeight l w

theorem PoissonSlices.test (hp : PoissonSlices μ P) (R : ℕ) (hl : valid l)
    (F : (↥(pieces l) → Record d J h β R) → Prop) :
    μ {t | F (piecesRead P R l t)} =
      ∑' w : {w // F w}, piecesWeight l w.val := by
  let E (w : {w // F w}) := {t | piecesRead P R l t = w.val}
  have he : {t | F (piecesRead P R l t)} = ⋃ w, E w := by
    ext t
    refine ⟨fun ht => Set.mem_iUnion.mpr ⟨⟨_,ht⟩,rfl⟩,fun ht => ?_⟩
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp ht
    change F (piecesRead P R l t)
    rw [show piecesRead P R l t = w.val from hw]
    exact w.property
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (Subtype.ext (Eq.trans (Eq.symm hi) hj))
  rw [he,measure_iUnion hd (fun w => (hp.increments R l hl w.val).1)]
  exact tsum_congr fun w => (hp.increments R l hl w.val).2

theorem PoissonSlices.same (hp : PoissonSlices μ P) (hq : PoissonSlices ν Q) :
    SameClocks μ P ν Q := by
  intro U I inst x f
  obtain ⟨l,hl,hx⟩ := real_cuts x Finset.univ
  choose g hg using fun i => read_pieces (A := ClockCube d U) (s := clockBins d J h β)
    (hx i (Finset.mem_univ _))
  let F (w : ↥(pieces l) → Record d J h β U) := f fun i => g i w
  refine Eq.trans ?_ (((hp.test U hl F).trans (hq.test U hl F).symm).trans ?_)
  · apply measure_congr
    filter_upwards [hp.joined U l hl] with t ht
    exact (congrArg f (funext fun i => hg i _ ht)).symm.to_iff
  · apply measure_congr
    filter_upwards [hq.joined U l hl] with t ht
    exact (congrArg f (funext fun i => hg i _ ht)).to_iff

end ClockGrid
end
end IsingStability.Stopped

/-! # The internal process has independent Poisson slices. Matching slices suffice for path cylinders. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}

namespace Schedule
variable (S : Schedule d J h β)
theorem origin_empty (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (R : ℕ) :
    ∀ᵐ t ∂seedLaw, (S.cube R t origin).1 = clockEmpty _ := by
  have hw := (S.heat_law hd hJ hb).words R origin (fun w => ¬w = clockEmpty _)
  rw [ae_iff]
  refine hw.trans ?_
  change ENNReal.ofReal (pushMass (fun w : Record d J h β R => ¬w = clockEmpty _)
    (clockRecordWeight _ 0) True) = 0
  rw [zero_weight]
  simp

theorem slices (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    PoissonSlices seedLaw S.cube where
  joined R l hl := by
    filter_upwards [S.origin_empty hd hJ hb R] with t ht
    exact ⟨ht,fun p hp => S.rings_prefix R (piece_order hl hp).1.le t⟩
  increments R l hl w := by
    classical
    let a (p : ↥(pieces l)) := p.val.1
    let b (p : ↥(pieces l)) := p.val.2
    have hs : Separated a b Finset.univ := by
      intro i hi j hj hne
      exact piece_disjoint hl i.property j.property (fun he => hne (Subtype.ext he))
    have h := S.ordered_disjoint hd (fun _ => R) Finset.univ
      (fun i _ => (piece_order hl i.property).1.le) hs w
    have eq : {t | piecesRead S.cube R l t = w} =
        {t | ∀ i ∈ (Finset.univ : Finset ↥(pieces l)), S.rings R (a i) (b i) t = w i} := by
      ext t
      simp only [Set.mem_ofPred_eq,Finset.mem_univ,forall_true_left,funext_iff]
      rfl
    rw [eq]
    exact h

variable {I : Type} [Fintype I]
theorem transfer (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : HeatLaw μ P) (hw : PoissonSlices μ P) (r : I → ℕ) (x : I → Span)
    (f : (∀ i, Shot d J h β (r i)) → Prop) :
    μ {t | f (fun i => P (r i) t (x i))} = seedLaw {t | f (fun i => S.cube (r i) t (x i))} :=
  he.joint_eq (S.heat_law hd hJ hb) hd (hw.same (S.slices hd hJ hb)) r x f
end Schedule

end ClockGrid
end
end IsingStability.Stopped
