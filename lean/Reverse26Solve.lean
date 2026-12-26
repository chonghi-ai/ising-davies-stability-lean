import Reverse26Distribution
import Reverse26Decode
import Heat26Order
import Heat26Event

/-! # Binned prefixes and the finite-cone heat solver on the space of point measures -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule

variable (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)

def heatHistory : Paths (Measure (Point d)) d J h β := solve (S.prefixes hd hJ hb)

abbrev Spins (d : ℕ) := Span → Bool → Spin (Fin d → ℤ)

def spins (M : Measure (Point d)) : Spins d :=
  fun x c z => (S.heatHistory hd hJ hb (innerRadius z) M x).2 c (innerSite z)

theorem heatHistory_event (R : ℕ) (F : Shot d J h β R → Prop) :
    MeasurableSet {p : Span × Measure (Point d) | F (S.heatHistory hd hJ hb R p.2 p.1)} :=
  solve_event _ (S.prefixes_event hd hJ hb) _ _

theorem spins_joint (c : Bool) (z : Fin d → ℤ) :
    Measurable (fun p : Span × Measure (Point d) => S.spins hd hJ hb p.2 p.1 c z) := by
  intro A _
  exact S.heatHistory_event hd hJ hb (innerRadius z) (fun w => w.2 c (innerSite z) ∈ A)

theorem spins_measurable : Measurable (S.spins hd hJ hb) := by
  refine Measurable.of_eval fun t => Measurable.of_eval fun c => Measurable.of_eval fun z => ?_
  intro A _
  have ht : Measurable (fun m : Measure (Point d) => (t,m)) := measurable_const.prodMk measurable_id
  exact ht (S.heatHistory_event hd hJ hb (innerRadius z) (fun w => w.2 c (innerSite z) ∈ A))

variable {P : Measure (Point d)}
theorem prefixes_good (hg : S.Good (S.selectData hd hJ hb P)) :
    GoodPrefixes (S.prefixes hd hJ hb) P :=
  ⟨hg.prefixes.start,hg.prefixes.clip,hg.prefixes.next,hg.prefixes.safe⟩

theorem spins_eq (hg : S.Good (S.selectData hd hJ hb P)) :
    S.spins hd hJ hb P = S.latticeSpin (S.selectData hd hJ hb P).1 := by
  have he := (S.prefixes_good hd hJ hb hg).unique hg.2.2.1.1 (fun _ _ => rfl)
  funext x c z
  unfold spins heatHistory latticeSpin
  rw [he]

theorem ordered_exact (hg : S.Good (S.selectData hd hJ hb P))
    (he : S.points (S.selectData hd hJ hb P) = P) (R : ℕ) {a b : Span} (hab : a ≤ b)
    (l : List (Point d)) : ReadsPoints P R a b l ↔ l = S.ordered hd hJ hb P R a b := by
  unfold ordered
  rw [min_eq_left hab]
  exact (show ReadsPoints P R a b l ↔ ReadsPoints (S.points (S.selectData hd hJ hb P)) R a b l
    by rw [he]).trans (S.stream_unique hg.1 hg.2.1 R hab l)

theorem ordered_bins (hg : S.Good (S.selectData hd hJ hb P)) (R : ℕ) (x : Span) :
    (S.ordered hd hJ hb P R origin x).map (discretize J h β) =
      siteBins (S.prefixes hd hJ hb R P x) := by
  rw [ordered,min_eq_left (show origin ≤ x from x.property)]
  exact S.decode_stream hg R x

section
variable [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}

theorem reconstruct (p : PoissonInput μ M) :
    ∀ᵐ t ∂μ,
      (∀ R a b, a ≤ b → ∀ l, ReadsPoints (M t) R a b l ↔ l = S.ordered hd hJ hb (M t) R a b) ∧
      (∀ R x, (S.ordered hd hJ hb (M t) R origin x).map (discretize J h β) =
        siteBins (S.heatHistory hd hJ hb R (M t) x).1) ∧
      FiniteCones (S.heatHistory hd hJ hb) (M t) ∧
      (∀ X, Harris J h β (M t) X ↔ X = S.spins hd hJ hb (M t)) ∧
      ∀ x, S.spins hd hJ hb (M t) x false ≤ S.spins hd hJ hb (M t) x true := by
  filter_upwards [S.select_ae hd hJ hb p] with t ht
  obtain ⟨hg,he⟩ := ht
  have hf := S.prefixes_good hd hJ hb hg
  refine ⟨fun R _ _ hab => S.ordered_exact hd hJ hb hg he R hab,?_,hf.cones,?_,?_⟩
  · intro R x
    rw [heatHistory,hf.word]
    exact S.ordered_bins hd hJ hb hg R x
  · intro X
    rw [S.spins_eq hd hJ hb hg]
    exact (show Harris J h β (M t) X ↔ Harris J h β
      (S.points (S.selectData hd hJ hb (M t))) X by rw [he]).trans hg.harris_iff
  rw [S.spins_eq hd hJ hb hg]
  exact hg.harris_order hg.harris hJ hb

theorem PoissonInput.solve_on_points (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (p : PoissonInput μ M) :
    ∃ F : Measure (Point d) → Spins d, Measurable F ∧
      (∀ c z, Measurable (fun v : Span × Measure (Point d) => F v.2 v.1 c z)) ∧
      ∀ᵐ t ∂μ, ∀ X, Harris J h β (M t) X ↔ X = F (M t) := by
  obtain ⟨T⟩ := schedules hd J h β
  exact ⟨_,T.spins_measurable hd hJ hb,T.spins_joint hd hJ hb,
    (T.reconstruct hd hJ hb p).mono fun _ h => h.2.2.2.1⟩

theorem PoissonInput.indistinguishable (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (p : PoissonInput μ M) {N : Ω → Measure (Point d)} {X Y : Ω → Spins d}
    (he : M =ᵐ[μ] N)
    (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t)) (hy : ∀ᵐ t ∂μ, Harris J h β (N t) (Y t)) :
    ∀ᵐ t ∂μ, ∀ x c z, X t x c z = Y t x c z := by
  obtain ⟨_,_,_,hu⟩ := p.solve_on_points hd hJ hb
  filter_upwards [he,hx,hy,hu] with t h h₁ h₂ h₃
  rw [← h] at h₂
  rw [(h₃ _).mp h₁,(h₃ _).mp h₂]
  exact fun _ _ _ => rfl

end
section

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : Ω → Measure (Point d)}
    {N : Ω' → Measure (Point d)} {X : Ω → Spins d} {Y : Ω' → Spins d}

theorem PoissonInput.joint_law (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (p : PoissonInput μ M) (q : PoissonInput ν N)
    (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t)) (hy : ∀ᵐ t ∂ν, Harris J h β (N t) (Y t)) :
    μ.map (fun t => (M t,X t)) = ν.map (fun t => (N t,Y t)) := by
  obtain ⟨S⟩ := schedules hd J h β
  let g (m : Measure (Point d)) := (m,S.spins hd hJ hb m)
  have hg : Measurable g := measurable_id.prodMk (S.spins_measurable hd hJ hb)
  have h₁ : (fun t => (M t,X t)) =ᵐ[μ] g ∘ M := by
    filter_upwards [S.reconstruct hd hJ hb p,hx] with t h ht
    exact Prod.ext rfl ((h.2.2.2.1 _).mp ht)
  have h₂ : (fun t => (N t,Y t)) =ᵐ[ν] g ∘ N := by
    filter_upwards [S.reconstruct hd hJ hb q,hy] with t h ht
    exact Prod.ext rfl ((h.2.2.2.1 _).mp ht)
  rw [Measure.map_congr h₁,Measure.map_congr h₂,← Measure.map_map hg p.1,
    ← Measure.map_map hg q.1,p.law hd q]

theorem PoissonInput.spin_law (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (p : PoissonInput μ M) (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t))
    (S : Schedule d J h β) :
    AEMeasurable X μ ∧ μ.map X = (common d).map (fun t => S.latticeSpin t.1) := by
  let g := S.spins hd hJ hb
  have hg : Measurable g := S.spins_measurable hd hJ hb
  have h₁ : X =ᵐ[μ] g ∘ M := by
    filter_upwards [S.reconstruct hd hJ hb p,hx] with t h ht
    exact (h.2.2.2.1 _).mp ht
  have q := S.borel_input hd hJ hb
  have h₂ : (fun t : Space d => S.latticeSpin t.1) =ᵐ[common d] g ∘ S.points := by
    filter_upwards [S.reconstruct hd hJ hb q,S.good_ae hd hJ hb] with t h ht
    exact (h.2.2.2.1 _).mp ht.harris
  refine ⟨⟨_,hg.comp p.1,h₁⟩,?_⟩
  rw [Measure.map_congr h₁,Measure.map_congr h₂,← Measure.map_map hg p.1,
    ← Measure.map_map hg q.1,p.law hd q]

end
section

variable [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)} {X : Ω → Spins d}

def gapAt (μ : Measure Ω) (X : Ω → Spins d) (t : Span) :=
  (μ {ω | X ω t true 0 ≠ X ω t false 0}).toReal

theorem PoissonInput.gap_eq (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (p : PoissonInput μ M) (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t))
    (S : Schedule d J h β) (t : Span) :
    gapAt μ X t = S.latticeGap t := by
  let A := {f : Spins d | f t true 0 ≠ f t false 0}
  have ht (c : Bool) : Measurable (fun f : Spins d => f t c 0) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply c).comp (measurable_pi_apply t))
  have ha : MeasurableSet A := (measurableSet_eq_fun (ht true) (ht false)).compl
  obtain ⟨hm,he⟩ := p.spin_law hd hJ hb hx S
  have hm' : Measurable (fun ω : Space d => S.latticeSpin ω.1) :=
    measurable_snd.comp (S.jointPath_measurable hd)
  have eq := congrArg (fun m : Measure (Spins d) => m A) he
  simp only [Measure.map_apply_of_aemeasurable hm ha,Measure.map_apply hm' ha] at eq
  exact congrArg ENNReal.toReal eq

theorem PoissonInput.lemma61 (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (p : PoissonInput μ M) (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t))
    (x : Span) (R : ℕ) (hr : 1 ≤ R) (L : ℕ) (hl : 2*R+3 ≤ L) :
    gapAt μ X x = uInfinity d J h β x.val ∧
    |uTorus d L (by omega) J h β x.val - gapAt μ X x| ≤ speedTheta d R x.val ∧
    Tendsto (sideGap d J h β x.val) atTop (𝓝 (gapAt μ X x)) := by
  obtain ⟨S⟩ := schedules hd J h β
  rw [p.gap_eq hd hJ hb hx S]
  exact S.lemma61_lattice hd hJ hb x R hr L hl

theorem PoissonInput.cor62 (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (p : PoissonInput μ M) (hx : ∀ᵐ t ∂μ, Harris J h β (M t) (X t)) (κ : ℝ) (hk : 0 ≤ κ) :
    let D := fun t => gapAt μ X ⟨max t 0,le_max_right _ _⟩
    (GapRelaxation D ↔ StableForAllBudgets d J h β κ) ∧
    (GapRelaxation D ↔ FixedRangeMixing d J h β κ) := by
  obtain ⟨S⟩ := schedules hd J h β
  have he := funext (p.gap_eq hd hJ hb hx S)
  rw [he]
  exact S.cor62_lattice hd hJ hb κ hk

end

end Schedule
end ClockGrid
end
end IsingStability.Stopped
