import Borel26Intensity

/-! # Borel sets via pointwise stabilization of finite-cut sets -/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {K I : Type}

namespace Schedule

def CutSet (A : Set (Point d)) : Prop :=
  MeasurableSet A ∧ ∃ s : Finset Span, ∀ t u : Span, (∀ r ∈ s, t ≤ r ↔ u ≤ r) →
    ∀ y, (t,y) ∈ A ↔ (u,y) ∈ A

inductive Temporal : Set (Point d) → Prop
  | basic (A : Set (Point d)) (ha : CutSet A) : Temporal A
  | limit (A : Set (Point d)) (B : ℕ → Set (Point d)) (hb : ∀ i, Temporal (B i))
      (he : ∀ p, ∀ᶠ i in atTop, p ∈ B i ↔ p ∈ A) : Temporal A

theorem temporal_meas {A : Set (Point d)} (ha : Temporal A) : MeasurableSet A := by
  induction ha with
  | basic A ha => exact ha.1
  | limit A B _ he ih =>
    have eq : A = ⋃ n, ⋂ m ≥ n, B m := by
      ext p
      obtain ⟨i,hi⟩ := eventually_atTop.mp (he p)
      simp only [Set.mem_iUnion,Set.mem_iInter]
      constructor
      · exact fun hp => ⟨i,fun m hm => (hi m hm).mpr hp⟩
      rintro ⟨j,hj⟩
      exact (hi (max i j) (le_max_left _ _)).mp (hj _ (le_max_right _ _))
    rw [eq]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => ih m

theorem temporal_empty (d : ℕ) : Temporal (∅ : Set (Point d)) :=
  .basic _ ⟨MeasurableSet.empty,∅,fun _ _ _ _ => Iff.rfl⟩

theorem temporal_compl {A : Set (Point d)} (ha : Temporal A) : Temporal Aᶜ := by
  induction ha with
  | basic A ha =>
    obtain ⟨hm,s,hs⟩ := ha
    exact .basic _ ⟨hm.compl,s,fun t u h y => not_congr (hs t u h y)⟩
  | limit A B _ he ih =>
    exact .limit _ (fun i => (B i)ᶜ) ih (fun p => (he p).mono fun _ h => not_congr h)

theorem temporal_union {A B : Set (Point d)} (ha : Temporal A) (hb : Temporal B) :
    Temporal (A ∪ B) := by
  classical
  induction ha with
  | basic A ha =>
    induction hb with
    | basic B hb =>
      obtain ⟨hm,s,hs⟩ := ha
      obtain ⟨hn,r,hr⟩ := hb
      exact .basic _ ⟨hm.union hn,s ∪ r,fun t u h y => or_congr
        (hs t u (fun x hx => h x (Finset.mem_union_left _ hx)) y)
        (hr t u (fun x hx => h x (Finset.mem_union_right _ hx)) y)⟩
    | limit B C _ he ih =>
      exact .limit _ (fun i => A ∪ C i) ih (fun p => (he p).mono fun _ h => or_congr Iff.rfl h)
  | limit A C _ he ih =>
    exact .limit _ (fun i => C i ∪ B) ih (fun p => (he p).mono fun _ h => or_congr h Iff.rfl)

theorem temporal_union_nat (A : ℕ → Set (Point d)) (ha : ∀ i, Temporal (A i)) :
    Temporal (⋃ i, A i) := by
  have hb (n : ℕ) : Temporal (⋃ i ≤ n, A i) := by
    induction n with
    | zero => simpa using ha 0
    | succ n ih =>
      rw [Set.biUnion_le_succ]
      exact temporal_union ih (ha _)
  refine .limit _ (fun n => ⋃ i ≤ n, A i) hb ?_
  intro p
  by_cases hp : p ∈ ⋃ i, A i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    filter_upwards [eventually_ge_atTop i] with n hn
    exact iff_of_true (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hn,hi⟩⟩) hp
  exact Eventually.of_forall fun _ => iff_of_false (fun h => hp (by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i,(Set.mem_iUnion.mp hi).choose_spec⟩)) hp

@[instance_reducible] def temporalSpace (d : ℕ) : MeasurableSpace (Point d) :=
  ⟨Temporal,temporal_empty d,fun _ => temporal_compl,temporal_union_nat⟩

theorem temporal_borel {A : Set (Point d)} (ha : MeasurableSet A) : Temporal A := by
  have h₁ : @Measurable _ _ (temporalSpace d) _ (Prod.fst : Point d → Span) := by
    let _ : OrderTopology Span := inferInstanceAs (OrderTopology (Set.Ici (0:ℝ)))
    apply measurable_of_Iic
    intro r
    exact Temporal.basic _ ⟨measurable_fst measurableSet_Iic,{r},
      fun _ _ h _ => h r (Finset.mem_singleton_self r)⟩
  have h₂ : @Measurable _ _ (temporalSpace d) _
      (Prod.snd : Point d → (Fin d → ℤ) × Mark) := by
    intro _ h
    exact Temporal.basic _ ⟨measurable_snd h,∅,fun _ _ _ _ => Iff.rfl⟩
  exact h₁.prodMk h₂ ha

end Schedule
end ClockGrid
end
end IsingStability.Stopped
