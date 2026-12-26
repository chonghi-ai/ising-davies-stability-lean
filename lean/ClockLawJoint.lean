import ClockLawTerminal

/-!
# Finite-window joint laws

The data consist of nonnegative masses on site lists, mark bins, and pairs
of terminal spin configurations. Every positive-mass atom has a witness
using real marks in its cells and the local update rule. The terminal
variables need not be independent of the sites, marks or exterior.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (x : A)

abbrev ClockJoint (A : Type) (s : Finset ℝ) :=
  ∀ n : ℕ, (Fin n → A) → (Fin n → ↥s) → (Bool → Spin A) → ℝ

def ClockSupport (q : ClockJoint A s) : Prop :=
  ∀ n u m U, 0 < q n u m U →
    ∃ v, (∀ j, v j ∈ clockCell s (m j)) ∧ rawHistory p depth k u v U

def ClockMarginals (t : ℝ) (q : ClockJoint A s) : Prop :=
  ∃ w : ∀ n : ℕ, (Fin n → A) → ℝ,
    ExchangeableClockLaw t w ∧
    ∀ n u m, (∑ U, q n u m U) = w n u * cellProduct s m

def SiteClockWindow (t y : ℝ) : Prop :=
  ∃ q : ClockJoint A s,
    (∀ n u m U, 0 ≤ q n u m U) ∧ ClockMarginals s t q ∧ ClockSupport s p depth k q ∧
    HasSum (fun n => ∑ u, ∑ m, terminalMoment x (q n u m)) y

variable (q : ClockJoint A s)

theorem clockMarginals_iff (t : ℝ) :
    ClockMarginals s t q ↔
      ∀ n u m, (∑ U, q n u m U) = orderedClockMass A t n * cellProduct s m := by
  constructor
  · rintro ⟨w,hp,hw⟩ n u m
    rw [hw, (exchangeableClock_iff t w).mp hp]
  · intro h
    exact ⟨fun n _ => orderedClockMass A t n, (exchangeableClock_iff _ _).mpr
      (fun _ _ => rfl), h⟩

theorem clockJoint_normalized [Nonempty A] (t : ℝ) (hm : ClockMarginals s t q)
    (hs : ∀ a ∈ s, a ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) :
    HasSum (fun n => ∑ u, ∑ m, ∑ U, q n u m U) 1 := by
  refine (clockEncode_normalized s A hs h1 t).congr_fun fun n => ?_
  simp only [(clockMarginals_iff s q t).mp hm]

def clockJointAt (n : ℕ) (a : Fin n → Toss A s) : (Bool → Spin A) → ℝ :=
  Function.extend (clockEncode s) (fun c => q n c.1 c.2) (fun _ => 0) a

omit [Fintype A] [DecidableEq A] in
theorem clockJointAt_encode {n : ℕ} (u : Fin n → A) (m : Fin n → ↥s) :
    clockJointAt s q n (clockEncode s (u,m)) = q n u m :=
  (clockEncode_injective s).extend_apply _ _ _

omit [Fintype A] in
theorem clockJointAt_law (hp : ∀ i σ, p i σ ∈ s)
    (hq : ∀ n u m U, 0 ≤ q n u m U) (hl : ClockSupport s p depth k q)
    (n : ℕ) (a : Fin n → Toss A s) (U : Bool → Spin A) :
    0 ≤ clockJointAt s q n a U ∧
      (0 < clockJointAt s q n a U → localHistory s p depth k a U) := by
  by_cases ha : a ∈ Set.range (clockEncode s)
  · obtain ⟨⟨u,m⟩,rfl⟩ := ha
    rw [clockJointAt_encode]
    refine ⟨hq n u m U, fun h => ?_⟩
    obtain ⟨v,hv,hu⟩ := hl n u m U h
    exact (rawHistory_iff_local s p depth k hp u v m hv U).mp hu
  · rw [clockJointAt, Function.extend_apply' _ _ _ ha]
    exact ⟨le_rfl, fun h => (lt_irrefl _ h).elim⟩

def clockConditional (n : ℕ) (a : Fin n → Toss A s) : ℝ :=
  terminalRatio x (clockJointAt s q n a) (periodicEnds s p a)

theorem clockConditional_local (hp : ∀ i σ, p i σ ∈ s)
    (hq : ∀ n u m U, 0 ≤ q n u m U) (hl : ClockSupport s p depth k q) :
    LocalResponse s p depth k x (clockConditional s p x q) := by
  intro n a
  have h := clockJointAt_law s p depth k q hp hq hl n a
  refine ⟨terminalRatio_bounds x _ (fun U => (h U).1) _, fun r hf => ?_⟩
  exact terminalRatio_forced x _ (fun U => (h U).1) _ r
    (hf _ (periodic_history s p depth k a)) (fun U hU => hf U ((h U).2 hU))

theorem siteClock_window (hp : ∀ i σ, p i σ ∈ s) (t y : ℝ)
    (hw : SiteClockWindow s p depth k x t y) : MarkedWindow s p depth k x t y := by
  obtain ⟨q,hq,hm,hl,he⟩ := hw
  have : Nonempty A := ⟨x⟩
  refine ⟨_, clockConditional_local s p depth k x q hp hq hl, he.congr_fun fun n => ?_⟩
  rw [wordResponse, ← clockEncode_average s t (clockConditional s p x q n)]
  apply Fintype.sum_congr
  intro u
  apply Fintype.sum_congr
  intro m
  rw [clockConditional, clockJointAt_encode, ← (clockMarginals_iff s q t).mp hm n u m,
    terminalRatio_eq x _ (hq n u m)]

end
end IsingStability.Stopped

