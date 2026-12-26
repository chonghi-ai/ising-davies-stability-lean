import AuditClockPair

/-! # On the original space the rational readings determine a regular modification -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : Paths Ω d J h β}

variable {S : Schedule d J h β}

theorem Schedule.close_events (S : Schedule d J h β) (hd : 0 < d) (R : ℕ) (x : Span) :
    Tendsto (fun n => seedLaw {t | S.cube R t x ≠ S.cube R t (asSpan (approach x n))})
      atTop (𝓝 0) := by
  let E (n : ℕ) := {t | S.cube R t x ≠ S.cube R t (asSpan (approach x n))}
  have hm (n : ℕ) : MeasurableSet (E n) := by
    let y (b : Bool) := if b then x else asSpan (approach x n)
    obtain ⟨_,_,_,h⟩ := S.cube_fdd hd R y
    have he := (h Prop (fun w => w true ≠ w false) True).1
    simp only [y, ↓reduceIte, Bool.false_eq_true, eq_iff_iff, iff_true] at he
    exact he
  have hh : ∀ t : Seed, ∀ᶠ n in atTop, t ∈ E n ↔ t ∈ (∅ : Set Seed) := by
    intro t
    obtain ⟨r,hr,hw⟩ := S.cube_right R t x
    filter_upwards [approach_right x r hr] with n hn
    simp only [E,Set.mem_ofPred_eq,hw _ hn.1.le hn.2,ne_eq,not_true_eq_false,Set.notMem_empty]
  simpa only [measure_empty] using (stable_events E ∅ hm hh).2

theorem ReadsLike.returns (hs : ReadsLike μ P S) (hd : 0 < d) (R : ℕ) (x : Span) :
    ∀ᵐ t ∂μ, ∀ k : ℕ, ∃ n ≥ k, P R t x = P R t (asSpan (approach x n)) := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto (S.close_events hd R x)
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← hs R x (asSpan (approach x n)) (fun a b => a ≠ b)]
  exact measure_mono fun _ ht he => ht ⟨n,hn,he⟩

def Modification (μ : Measure Ω) (P Q : Paths Ω d J h β) :=
  ∀ R x, ∀ᵐ t ∂μ, P R t x = Q R t x

open scoped Classical in
def rightVersion (P : Paths Ω d J h β) : Paths Ω d J h β :=
  fun R t x => if h : flatGrid P t R then right h.1 h.2 x.val x.property else P R t origin

omit [MeasurableSpace Ω] in
/-- Including the fallback on the exceptional samples, both one-sided properties hold. -/
theorem rightVersion_sides (P : Paths Ω d J h β) (R : ℕ) (t : Ω) (x : Span) :
    (∃ r, x.val < r ∧ ∀ y : Span, x.val ≤ y.val → y.val < r →
      rightVersion P R t y = rightVersion P R t x) ∧
    (0 < x.val → ∃ a l, 0 ≤ l ∧ l < x.val ∧ ∀ y : Span, l < y.val → y.val < x.val →
      rightVersion P R t y = a) := by
  by_cases h : flatGrid P t R
  · simp only [rightVersion,dite_eq_left h]
    obtain ⟨r,hr,hf⟩ := right_piece h.1 h.2 x.val x.property
    refine ⟨⟨r,hr,fun y hy ht => hf y.val hy ht⟩,fun hx => ?_⟩
    obtain ⟨a,l,hl,hx',he⟩ := left_piece h.1 h.2 x.val hx
    exact ⟨a,l,hl,hx',fun y hy ht => he y.val y.property hy ht⟩
  · simp only [rightVersion,dite_eq_right h]
    exact ⟨⟨_,lt_add_one _,fun _ _ _ => True.intro⟩,fun hx => ⟨_,0,le_rfl,hx,fun _ _ _ => rfl⟩⟩

theorem rightVersion_local (P : Paths Ω d J h β) (μ : Measure Ω) :
    RightLocal μ (rightVersion P) :=
  Eventually.of_forall fun t R x => (rightVersion_sides P R t x).1

theorem HeatLaw.regular_version (hp : HeatLaw μ P) (hs : ReadsLike μ P S) (hd : 0 < d) :
    Modification μ P (rightVersion P) := by
  intro R x
  filter_upwards [hp.flat hs,hs.returns hd R x] with t ht he
  rw [rightVersion,dite_eq_left (ht R)]
  obtain ⟨r,hr,hr'⟩ := right_spec (ht R).1 (ht R).2 x.val x.property
  obtain ⟨k,hk⟩ := eventually_atTop.mp (approach_right x r hr)
  obtain ⟨n,hn,heq⟩ := he k
  exact heq.trans (hr' _ (hk n hn).1 (hk n hn).2)

variable {Q : Paths Ω d J h β}

theorem Modification.heat (hm : Modification μ P Q) (hp : HeatLaw μ P) : HeatLaw μ Q where
  legal R x := by
    filter_upwards [hm R x,hp.legal R x] with t ht he
    rwa [← ht]
  clip {R U} hr x := by
    filter_upwards [hm R x,hm U x,hp.clip hr x] with t ht hu he
    rwa [← ht,← hu]
  words R x F := by
    refine Eq.trans ?_ (hp.words R x F)
    apply measure_congr
    filter_upwards [hm R x] with t ht
    rw [ht]

theorem Modification.reads (hm : Modification μ P Q) (hs : ReadsLike μ P S) : ReadsLike μ Q S := by
  intro R x y F
  refine Eq.trans ?_ (hs R x y F)
  apply measure_congr
  filter_upwards [hm R x,hm R y] with t ht hu
  rw [ht,hu]

theorem Modification.joint (hm : Modification μ P Q) {I : Type} [Countable I]
    (r : I → ℕ) (x : I → Span) (F : (∀ i, Shot d J h β (r i)) → Prop) :
    {t | F (fun i => P (r i) t (x i))} =ᵐ[μ] {t | F (fun i => Q (r i) t (x i))} := by
  filter_upwards [ae_all_iff.mpr fun i => hm (r i) (x i)] with t ht
  exact (congrArg F (funext ht)).to_iff

end ClockGrid
end
end IsingStability.Stopped
