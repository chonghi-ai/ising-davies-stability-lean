import CoreTensor
import ShellGraph
import PauliDavies

/-!
# The actual site operator in the three-register chart

The full configuration carries the core, the two shared layers, and the
exterior. Frequencies are differences of the full graph Hamiltonian.
Interior and exterior formulas below are equalities of linear maps on the
whole matrix algebra, before any restriction to classical registers.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev Basis3 (C S E : Type) := Label C S × Spin E

variable {C S E : Type}

def chart3 (C S E : Type) : Basis3 C S E ≃ Spin (Vertex C S E) :=
  ((splitSpin C S).symm.prodCongr (Equiv.refl (Spin E))).trans (splitSpin (C ⊕ S) E).symm

theorem chart_inside (x : Basis3 C S E) (i : C ⊕ S) : chart3 C S E x (.inl i) = bit i x.1 := rfl

theorem chart_outside (x : Basis3 C S E) (o : S ⊕ E) :
    chart3 C S E x (away C o) = bit o (sharedPart x) := by
  cases o <;> rfl

variable [DecidableEq C] [DecidableEq S] [DecidableEq E]

def physicalFlip (i : Vertex C S E) : Basis3 C S E ≃ Basis3 C S E :=
  match i with
  | .inl b => (flipAt b).prodCongr (Equiv.refl (Spin E))
  | .inr e => outsideFlip (flipAt (.inr e))

theorem physicalFlip_away (o : S ⊕ E) :
    physicalFlip (away C o) = outsideFlip (flipAt o) := by
  cases o <;> rfl

theorem physicalFlip_chart (i : Vertex C S E) (x : Basis3 C S E) :
    chart3 C S E (physicalFlip i x) =
      Function.update (chart3 C S E x) i (!(chart3 C S E x i)) := by
  funext k
  rcases x with ⟨⟨c,s⟩,e⟩
  rw [Function.update_apply]
  rcases i with (i|i)|i <;> rcases k with (k|k)|k <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  · change Function.update c i (!(c i)) k = if k = i then !(c i) else c k
    rw [Function.update_apply]
  · rfl
  · rfl
  · rfl
  · change Function.update s i (!(s i)) k = if k = i then !(s i) else s k
    rw [Function.update_apply]
  · rfl
  · rfl
  · rfl
  · change Function.update e i (!(e i)) k = if k = i then !(e i) else e k
    rw [Function.update_apply]

theorem physicalFlip_involutive (i : Vertex C S E) : Function.Involutive (physicalFlip i) := by
  intro x
  apply (chart3 C S E).injective
  rw [physicalFlip_chart, physicalFlip_chart, Function.update_self, Bool.not_not,
    Function.update_idem, Function.update_eq_self]

theorem flip_shared_agree (o : S ⊕ E) (l : S) (x y : Label S E) :
    (flipAt o x).1 l = (flipAt o y).1 l ↔ x.1 l = y.1 l := by
  cases o with
  | inl j =>
    by_cases h : l = j
    · subst l
      change Function.update x.1 j (!(x.1 j)) j = Function.update y.1 j (!(y.1 j)) j ↔ _
      simp
    · exact (by simp [flipAt, Function.update_of_ne h])
  | inr => rfl

variable [Fintype C] [Fintype S] [Fintype E]
  (g : ShellGraph C S E) (J h β κ : ℝ)

def physicalLoss (i : Vertex C S E) (x : Basis3 C S E) : ℝ :=
  graphEnergy g.N J h (chart3 C S E x) -
    graphEnergy g.N J h (chart3 C S E (physicalFlip i x))

def physicalSite (i : Vertex C S E) : Block (Basis3 C S E) →ₗ[ℝ] Block (Basis3 C S E) :=
  siteOp (physicalFlip i) (fun x => chart3 C S E x i) (physicalLoss g J h i) (isingRate β) κ

theorem physical_dual (i : Vertex C S E) (M O : Block (Basis3 C S E)) :
    matrixTrace _ (physicalSite g J h β κ i M * O) =
      matrixTrace _ (M * heisenbergSite (physicalFlip i) (fun x => chart3 C S E x i)
        (physicalLoss g J h i) (isingRate β) κ O) := by
  apply siteOp_trace_dual _ _ _ _ _ (physicalFlip_involutive i)
  intro x
  rw [physicalFlip_chart, Function.update_self]

theorem physicalLoss_field (i : Vertex C S E) (x : Basis3 C S E) :
    physicalLoss g J h i x = isingLoss (chart3 C S E x i) (graphField g.N J h i (chart3 C S E x)) := by
  rw [physicalLoss, physicalFlip_chart, graphEnergy_flip g.N J h g.symm i (g.loopless i)]

/-- The filler outside the relevant neighbourhood is immaterial, as proved below. -/
def ballField (i : Inner g) (x : Label C S) : ℝ :=
  graphField g.N J h (.inl i.val) (chart3 C S E (x, fun _ => false))

def outerField (o : Outer g) (x : Label S E) : ℝ :=
  graphField g.N J h (away C o.val) (chart3 C S E ((fun _ => false, x.1), x.2))

omit [DecidableEq C] [DecidableEq S] [DecidableEq E] [Fintype C] [Fintype S] [Fintype E] in
theorem inner_field_eq (i : Inner g) (x : Basis3 C S E) :
    graphField g.N J h (.inl i.val) (chart3 C S E x) = ballField g J h i x.1 := by
  unfold ballField graphField
  congr 2
  refine Finset.sum_congr rfl ?_
  rintro (b|e) he
  · rfl
  · exact (inner_neighbours g i e he).elim

omit [DecidableEq C] [DecidableEq S] [DecidableEq E] [Fintype C] [Fintype S] [Fintype E] in
theorem outer_field_eq (o : Outer g) (x : Basis3 C S E) :
    graphField g.N J h (away C o.val) (chart3 C S E x) = outerField g J h o (sharedPart x) := by
  unfold outerField graphField
  congr 2
  refine Finset.sum_congr rfl ?_
  rintro ((c|s)|e) he
  · exact (outer_neighbours g o c he).elim
  · rfl
  · rfl

theorem physical_inner (i : Inner g) :
    physicalSite g J h β κ (.inl i.val) =
      interiorSite (W := Spin E) i.val (ballField g J h i) β κ := by
  have hw : physicalLoss g J h (.inl i.val) =
      fun x => isingLoss (bit i.val x.1) (ballField g J h i x.1) := by
    funext x
    rw [physicalLoss_field, chart_inside, inner_field_eq]
  rw [physicalSite, hw]
  rfl

def pBall (i : Inner g) (x : Label C S) : ℝ := isingProb β (ballField g J h i x)

omit [DecidableEq C] [DecidableEq S] [DecidableEq E] [Fintype C] [Fintype S] [Fintype E] in
theorem pBall_mem (i : Inner g) (x : Label C S) : pBall g J h β i x ∈ Set.Icc 0 1 :=
  isingProb_mem _ _

/-- Lemma 4.3(a), for every interior site including the inner shared layer. -/
theorem interior_updates_graph (i : Inner g) (x : Label C S) (v : Block (Spin E)) :
    physicalSite g J h β κ (.inl i.val) (packBlocks (atom x v)) =
      packBlocks (weigh (pBall g J h β i x) (fun a => atom (writeSpin i.val x a) v) - atom x v) := by
  rw [physical_inner, interior_updates]
  rfl

def outerSite (o : Outer g) : Block (Label S E) →ₗ[ℝ] Block (Label S E) :=
  siteOp (flipAt o.val) (bit o.val)
    (fun x => isingLoss (bit o.val x) (outerField g J h o x)) (isingRate β) κ

theorem physical_outer (o : Outer g) :
    physicalSite g J h β κ (away C o.val) = coreTensor (outerSite g J h β κ o) := by
  have hw : physicalLoss g J h (away C o.val) =
      fun x => isingLoss (bit o.val (sharedPart x)) (outerField g J h o (sharedPart x)) := by
    funext x
    rw [physicalLoss_field, chart_outside, outer_field_eq]
  rw [outerSite, coreTensor_site, physicalSite, physicalFlip_away, hw]
  simp only [chart_outside]

end
end IsingStability.Stopped
