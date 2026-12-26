import EventOffset

/-! # A deterministic mass formula for random choices of disjoint tape coordinates -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}

open ClockPast UniformMark MeasureTheory
open scoped ENNReal
variable {J h β : ℝ} {I : Type} [Fintype I] {a b : I → Span} {r : I → ℕ}

theorem tape_fibre {X : Type} [Countable X] (W : Set Seed) (hW : MeasurableSet W)
    (f : Seed → X) (hf : ∀ x, MeasurableSet {t | f t = x}) (H : X → Set (Tape d))
    (hH : ∀ x, MeasurableSet (H x)) (K : ℝ≥0∞) (hc : ∀ t ∈ W, noise d (H (f t)) = K) :
    MeasurableSet {ω : Space d | ω.1 ∈ W ∧ ω.2 ∈ H (f ω.1)} ∧
      common d {ω | ω.1 ∈ W ∧ ω.2 ∈ H (f ω.1)} = seedLaw W * K := by
  let A (x) := W ∩ {t | f t = x}
  let B (x) := A x ×ˢ H x
  have ha (x) : MeasurableSet (A x) := hW.inter (hf x)
  have hb (x) : MeasurableSet (B x) := (ha x).prod (hH x)
  have da : Pairwise (Function.onFun Disjoint A) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi.2) hj.2)
  have db : Pairwise (Function.onFun Disjoint B) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (da h) hi.1 hj.1
  have ea : W = ⋃ x, A x :=
    Set.ext fun t => ⟨fun h => Set.mem_iUnion.mpr ⟨_,h,rfl⟩,fun h => by
      obtain ⟨_,hh⟩ := Set.mem_iUnion.mp h
      exact hh.1⟩
  have eb : {ω : Space d | ω.1 ∈ W ∧ ω.2 ∈ H (f ω.1)} = ⋃ x, B x := by
    ext ω
    constructor
    · exact fun h => Set.mem_iUnion.mpr ⟨_,⟨h.1,rfl⟩,h.2⟩
    intro h
    obtain ⟨x,hx,hh⟩ := Set.mem_iUnion.mp h
    exact ⟨hx.1, (show f ω.1 = x from hx.2).symm ▸ hh⟩
  rw [eb]
  refine ⟨MeasurableSet.iUnion hb,?_⟩
  rw [measure_iUnion db hb,ea,measure_iUnion da ha,← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [show common d (B x) = _ from common_rectangle (A x) (H x)]
  rcases (A x).eq_empty_or_nonempty with hh|⟨t,ht,he⟩
  · rw [hh,measure_empty,zero_mul,zero_mul]
  · exact congrArg (seedLaw (A x) * ·) ((show f t = x from he) ▸ hc t ht)

namespace Schedule
variable (S : Schedule d J h β)

theorem offsets_measurable (hd : 0 < d) (r : I → ℕ) (a : I → Span) (z : ∀ i, SiteOffsets d (r i)) :
    MeasurableSet {t | (fun i => S.offset (r i) t (a i)) = z} := by
  obtain ⟨_,_,_,_,_,h⟩ := S.mixed_fdd hd r a
  exact (h _ (fun w i => clockProfile (w i).1.2.1) z).1

def intervalNoise (w : ∀ i, Record d J h β (r i)) (E : ∀ i, Fin (w i).1 → Set Mark)
    (z : ∀ i, SiteOffsets d (r i)) : Set (Tape d) :=
  {v | ∀ i j, sampler _ (clockBins_bounds d J h β) v (shiftedKey (z i) (w i).2.1 j) ((w i).2.2 j) ∈ E i j}

theorem intervalNoise_measurable (w : ∀ i, Record d J h β (r i))
    (E : ∀ i, Fin (w i).1 → Set Mark) (hE : ∀ i j, MeasurableSet (E i j))
    (z : ∀ i, SiteOffsets d (r i)) : MeasurableSet (intervalNoise w E z) := by
  simp only [intervalNoise,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    ((redraw_measurable _ (clockBins_bounds d J h β) ((w i).2.2 j)).comp
      (measurable_pi_apply (shiftedKey (z i) (w i).2.1 j))) (hE i j)

theorem intervalNoise_mass (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (w : ∀ i, Record d J h β (r i)) (E : ∀ i, Fin (w i).1 → Set Mark)
    (hE : ∀ i j, MeasurableSet (E i j)) (t : Seed)
    (hw : ∀ i, S.rings (r i) (a i) (b i) t = w i) :
    noise d (intervalNoise w E fun i => S.offset (r i) t (a i)) =
      ∏ i, ∏ j, unitLaw (redraw _ (clockBins_bounds d J h β) ((w i).2.2 j) ⁻¹' E i j) := by
  let f : (Σ i, Fin (w i).1) ↪ RingKey d :=
    ⟨_,S.interval_keys hab hs w t hw⟩
  let H (p : Σ i, Fin (w i).1) :=
    redraw _ (clockBins_bounds d J h β) ((w p.1).2.2 p.2) ⁻¹' E p.1 p.2
  have he : intervalNoise w E (fun i => S.offset (r i) t (a i)) =
      {v | ∀ p, v (f p) ∈ H p} := by
    ext v
    constructor
    · rintro hv ⟨i,j⟩
      exact hv i j
    exact fun hv i j => hv ⟨i,j⟩
  rw [he,noise_box f H (fun p => redraw_measurable _ (clockBins_bounds d J h β)
    ((w p.1).2.2 p.2) (hE p.1 p.2)),Fintype.prod_sigma]

end Schedule

end ClockGrid
end
end IsingStability.Stopped

