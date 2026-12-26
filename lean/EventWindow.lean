import EventFibre

/-! # Testing ordered sites and unbinned marks without the auxiliary event labels -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}

open ClockPast UniformMark MeasureTheory
open scoped ENNReal
variable {J h β : ℝ} {I : Type} [Fintype I] {a b : I → Span} {r : I → ℕ}

def orderedBox (u : Fin n → ClockCube d R) (E : Fin n → Set Mark)
    (y : TrueWord d R (clockBins d J h β)) : Prop :=
  ∃ v : Fin n → Mark, (∀ j, v j ∈ E j) ∧
    y.map (fun p => (p.1,p.2.2.2)) = List.ofFn (fun i => (u i,v i))

theorem orderedBox_iff (F : RingKey d → ↥(clockBins d J h β) → Mark) (z : SiteOffsets d R)
    (u : Fin n → ClockCube d R) (E : Fin n → Set Mark) (w : Record d J h β R) :
    orderedBox (J := J) (h := h) (β := β) u E (realWord F z w) ↔
    ∃ m : Fin n → ↥(clockBins d J h β), w = ⟨n,u,m⟩ ∧
      ∀ j, F (shiftedKey z u j) (m j) ∈ E j := by
  constructor
  · rcases w with ⟨k,y,m⟩
    rintro ⟨v,hv,he⟩
    have hk : k = n := by simpa [realWord] using congrArg List.length he
    subst k
    simp only [realWord,List.map_ofFn] at he
    have hh := List.ofFn_injective he
    have hy : y = u := funext fun i => congrArg Prod.fst (congrFun hh i)
    subst y
    refine ⟨m,rfl,fun i => ?_⟩
    have hi : F (shiftedKey z u i) (m i) = v i := congrArg Prod.snd (congrFun hh i)
    rw [hi]
    exact hv i
  rintro ⟨m,rfl,h⟩
  refine ⟨_,h,?_⟩
  rw [realWord,List.map_ofFn]
  rfl

namespace Schedule
variable (S : Schedule d J h β)

def fixedRaw (a b : I → Span) (w : ∀ i, Record d J h β (r i))
    (E : ∀ i, Fin (w i).1 → Set Mark) : Set (Space d) :=
  {ω | (∀ i, S.rings (r i) (a i) (b i) ω.1 = w i) ∧
       ω.2 ∈ intervalNoise w E (fun i => S.offset (r i) ω.1 (a i))}

theorem fixedRaw_mass (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (w : ∀ i, Record d J h β (r i)) (E : ∀ i, Fin (w i).1 → Set Mark)
    (hE : ∀ i j, MeasurableSet (E i j)) :
    MeasurableSet (S.fixedRaw a b w E) ∧
    common d (S.fixedRaw a b w E) =
      (∏ i, ENNReal.ofReal (clockRecordWeight _ ((b i).val-(a i).val) (w i))) *
        ∏ i, ∏ j, unitLaw (redraw _ (clockBins_bounds d J h β) ((w i).2.2 j) ⁻¹' E i j) := by
  have hw := S.ordered_disjoint hd r Finset.univ (fun i _ => hab i) hs w
  simp only [Finset.mem_univ, forall_true_left] at hw
  rw [← hw.2]
  exact tape_fibre _ hw.1 (fun t i => S.offset (r i) t (a i)) (S.offsets_measurable hd r a)
    _ (intervalNoise_measurable w E hE) _ (S.intervalNoise_mass hab hs w E hE)

variable {N : I → ℕ}

def intervalBoxes (r : I → ℕ) (a b : I → Span) (u : ∀ i, Fin (N i) → ClockCube d (r i))
    (E : ∀ i, Fin (N i) → Set Mark) : Set (Space d) :=
  {ω | ∀ i, orderedBox (J := J) (h := h) (β := β) (u i) (E i)
    (S.rawRings (sampler _ (clockBins_bounds d J h β) ω.2) (r i) (a i) (b i) ω.1)}

omit [Fintype I] in
theorem intervalBoxes_split (r : I → ℕ) (a b : I → Span) (u : ∀ i, Fin (N i) → ClockCube d (r i))
    (E : ∀ i, Fin (N i) → Set Mark) :
    S.intervalBoxes r a b u E =
      ⋃ m : ∀ i, Fin (N i) → ↥(clockBins d J h β),
        S.fixedRaw (r := r) a b (fun i => ⟨N i,u i,m i⟩) E := by
  ext ω
  simp only [intervalBoxes,Set.mem_ofPred_eq,rawRings,orderedBox_iff,Set.mem_iUnion]
  constructor
  · intro h
    choose m hm hn using h
    exact ⟨m,hm,hn⟩
  rintro ⟨m,hm,hn⟩ i
  exact ⟨m i,hm i,hn i⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

