import EventPoisson

/-! # Measurable cuts that may depend on the complete sample -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I]

namespace Schedule
variable (S : Schedule d J h β) (hd : 0 < d)
variable {a b : Ω → I → Span} {f : Ω → Space d}
variable (ha : Measurable a) (hb : Measurable b) (hf : Measurable f) {r : I → ℕ}

include hd ha hb hf in
theorem fixedRaw_at (w : ∀ i, Record d J h β (r i))
    (E : ∀ i, Fin (w i).1 → Set Mark) (hE : ∀ i j, MeasurableSet (E i j)) :
    MeasurableSet {ω | f ω ∈ S.fixedRaw (a ω) (b ω) w E} := by
  let p (c : Ω → I → Span) (ω : Ω) (i : I) := (S.cube (r i) (f ω).1 (c ω i)).1
  have read_atom (c : Ω → I → Span) (hc : Measurable c)
      (v : ∀ i, Record d J h β (r i)) : MeasurableSet {ω | p c ω = v} := by
    simp only [funext_iff, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hm : Measurable (fun ω => (c ω i,(f ω).1)) :=
      ((measurable_pi_apply i).comp hc).prodMk hf.fst
    exact hm (S.cube_joint_event hd _ (fun z => z.1 = v i))
  let A (v u : ∀ i, Record d J h β (r i)) :=
    {ω | p a ω = v} ∩ {ω | p b ω = u} ∩
    {ω | ∀ i, suffix (v i) (u i) = w i} ∩
    {ω | (f ω).2 ∈ intervalNoise w E (fun i => clockProfile (v i).2.1)}
  have eq : {ω | f ω ∈ S.fixedRaw (a ω) (b ω) w E} = ⋃ v, ⋃ u, A v u := by
    ext ω
    simp only [A,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨p a ω,p b ω,⟨⟨rfl,rfl⟩,h.1⟩,h.2⟩
    rintro ⟨v,u,⟨⟨rfl,rfl⟩,hh⟩,hv⟩
    exact ⟨hh,hv⟩
  rw [eq]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun u =>
    (((read_atom a ha v).inter (read_atom b hb u)).inter
      (MeasurableSet.const _)).inter (hf.snd (intervalNoise_measurable w E hE _))

include hd ha hb hf in
theorem intervalBoxes_at {N : I → ℕ} (r : I → ℕ) (u : ∀ i, Fin (N i) → ClockCube d (r i))
    (E : ∀ i, Fin (N i) → Set Mark) (hE : ∀ i j, MeasurableSet (E i j)) :
    MeasurableSet {ω | f ω ∈ S.intervalBoxes r (a ω) (b ω) u E} := by
  let W (m : ∀ i, Fin (N i) → ↥(clockBins d J h β)) (i : I) :
      Record d J h β (r i) := ⟨N i,u i,m i⟩
  have eq : {ω | f ω ∈ S.intervalBoxes r (a ω) (b ω) u E} =
      ⋃ m, {ω | f ω ∈ S.fixedRaw (a ω) (b ω) (W m) E} := by
    ext ω
    simp only [Set.mem_ofPred_eq,intervalBoxes_split,Set.mem_iUnion,W]
  rw [eq]
  exact MeasurableSet.iUnion fun m => S.fixedRaw_at hd ha hb hf (W m) E hE

end Schedule

end ClockGrid
end
end IsingStability.Stopped

