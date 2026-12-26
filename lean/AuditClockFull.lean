import AuditClockRight

/-! # Common full set for every radius, every real cut and every subdivision -/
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

/-- All quantifiers here are inside the single almost-sure statement below. -/
structure CoherentPath (P : Paths Ω d J h β) (t : Ω) : Prop where
  start : ∀ R, (P R t origin).1 = clockEmpty _
  legal : ∀ R x, followsHeat (P R t x)
  clip : ∀ {R U} (hr : R ≤ U) (x : Span), P R t x = clipAtom _ (clockInclude d hr) (P U t x)
  next : ∀ R (x y : Span), x ≤ y → Follows (P R t x) (P R t y)

theorem HeatLaw.empty_prefix (hp : HeatLaw μ P) (R : ℕ) :
    ∀ᵐ t ∂μ, (P R t origin).1 = clockEmpty _ := by
  rw [ae_iff]
  refine (hp.words R origin (fun w => ¬w = clockEmpty _)).trans ?_
  change ENNReal.ofReal (pushMass (fun w : Record d J h β R => ¬w = clockEmpty _)
    (clockRecordWeight _ 0) True) = 0
  rw [zero_weight]
  simp

theorem HeatLaw.all_cuts (hp : HeatLaw μ P) (hs : ReadsLike μ P S)
    (hr : RightLocal μ P) : ∀ᵐ t ∂μ, CoherentPath P t := by
  have hl : ∀ᵐ t ∂μ, ∀ R q, followsHeat (P R t (asSpan q)) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => hp.legal _ _
  filter_upwards [ae_all_iff.mpr hp.empty_prefix, hl, hp.rational_clip, hs.rational_steps, hr]
    with t h0 ht hc hf hw
  refine ⟨h0,?_,?_,?_⟩
  · intro R x
    obtain ⟨r,hx,he⟩ := hw R x
    obtain ⟨q,hq,hu⟩ := between_times x.property hx
    rw [← he (asSpan q) hq.le hu]
    exact ht _ _
  · intro R U hu x
    obtain ⟨r,hx,he⟩ := hw R x
    obtain ⟨s,hy,he'⟩ := hw U x
    obtain ⟨q,hq,hh⟩ := between_times x.property (lt_min hx hy)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
    rw [← he (asSpan q) hq.le h₁,← he' (asSpan q) hq.le h₂]
    exact hc _ _ hu q
  intro R x y hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact Follows.refl _
  obtain ⟨r,hx,he⟩ := hw R x
  obtain ⟨s,hy,he'⟩ := hw R y
  obtain ⟨q,hq,hh⟩ := between_times x.property (lt_min hx (show x.val < y.val from hlt))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  obtain ⟨p,hp,hu⟩ := between_times y.property hy
  rw [← he (asSpan q) hq.le h₁,← he' (asSpan p) hp.le hu]
  exact hf _ q p (stamp_mono.mp (h₂.trans hp)).le

section Path
omit [MeasurableSpace Ω]
variable {t : Ω} {x y z : Span}

def cutWord (P : Paths Ω d J h β) (R : ℕ) (t : Ω) (x y : Span) :=
  suffix (P R t x).1 (P R t y).1

theorem CoherentPath.segment (hc : CoherentPath P t) (R : ℕ) (hxy : x ≤ y) :
    clockConcat _ (P R t x).1 (cutWord P R t x y) = (P R t y).1 ∧
    clockContinue (clockBins d J h β) (torusProb J h β) (torusDepth (clockCentre d R))
      (R+1) (P R t x).2 (cutWord P R t x y) (P R t y).2 := by
  obtain ⟨w,hw,hc⟩ := hc.next R _ _ hxy
  unfold cutWord
  rw [← hw,suffix_concat]
  exact ⟨rfl,hc⟩

theorem CoherentPath.concat (hc : CoherentPath P t) (R : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) :
    clockConcat _ (cutWord P R t x y) (cutWord P R t y z) = cutWord P R t x z := by
  have he := (hc.segment R hyz).1
  rw [← (hc.segment R hxy).1,clockConcat_assoc] at he
  conv_rhs => rw [cutWord,← he,suffix_concat]

theorem CoherentPath.project (hc : CoherentPath P t) {R U : ℕ} (hr : R ≤ U) (hxy : x ≤ y) :
    clockClip _ (clockInclude d hr) (cutWord P U t x y) = cutWord P R t x y := by
  have he := congrArg (clockClip _ (clockInclude d hr)) (hc.segment U hxy).1
  rw [clockClip_concat] at he
  unfold cutWord
  rw [hc.clip hr x,hc.clip hr y]
  change _ = suffix (clockClip _ (clockInclude d hr) _) (clockClip _ (clockInclude d hr) _)
  rw [← he,suffix_concat]
  rfl

open Schedule

theorem CoherentPath.variation (hc : CoherentPath P t) (R : ℕ) (T : Span) {n : ℕ}
    (u : ℕ → Span) (hu : ∀ i, i < n → u i ≤ u (i+1))
    (hm : ∀ i, i < n → P R t (u i) ≠ P R t (u (i+1))) (hb : u n ≤ T) :
    n ≤ (P (wide d R) t T).1.1 := by
  induction n generalizing T with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hle := hu n (Nat.lt_succ_self n)
    have hn := ih (u n) (fun i hi => hu i (by omega)) (fun i hi => hm i (by omega)) le_rfl
    have hs := hc.next (wide d R) _ _ hle
    refine le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt hn ?_)) (hc.next _ _ _ hb).ordered.1
    refine lt_of_le_of_ne hs.ordered.1 (fun he => hm n (Nat.lt_succ_self _) ?_)
    rw [hc.clip (le_wide d R) _,hc.clip (le_wide d R) (u (n+1))]
    exact stable_clip hs he

end Path

theorem HeatLaw.regular_coherent (hp : HeatLaw μ P) (hs : ReadsLike μ P S) (hd : 0 < d) :
    ∀ᵐ t ∂μ, CoherentPath (rightVersion P) t := by
  have hm := hp.regular_version hs hd
  exact (hm.heat hp).all_cuts (hm.reads hs) (rightVersion_local _ _)

theorem HeatLaw.regular_iff (hp : HeatLaw μ P) (hs : ReadsLike μ P S) (hd : 0 < d) :
    RightLocal μ P ↔ ∀ᵐ t ∂μ, ∀ R x, P R t x = rightVersion P R t x := by
  constructor
  · intro hr
    have hm := hp.regular_version hs hd
    exact hp.indistinguishable (hm.heat hp) hd hr (rightVersion_local _ _)
      (fun U q => (hm U (asSpan q)).mono (fun _ he => congrArg Sigma.fst he))
  intro ht
  filter_upwards [ht] with t he
  intro R x
  obtain ⟨r,hr,hf⟩ := (rightVersion_sides P R t x).1
  exact ⟨r,hr,fun y h₁ h₂ => (he _ _).trans ((hf _ h₁ h₂).trans (he _ _).symm)⟩

end ClockGrid
end
end IsingStability.Stopped
