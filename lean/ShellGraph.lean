import IsingEnergy

/-!
# A core, two shared layers, and the exterior

Depth may be chosen as graph distance from the centre. Each edge changes
depth by at most one. The decomposition of the sites is independent of
any spin configuration or dynamical assumption.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev Vertex (C S E : Type) := (C ⊕ S) ⊕ E

def away {S E : Type} (C : Type) : S ⊕ E → Vertex C S E
  | .inl s => .inl (.inr s)
  | .inr e => .inr e

structure ShellGraph (C S E : Type) where
  R : ℕ
  depth : Vertex C S E → ℕ
  N : Vertex C S E → Finset (Vertex C S E)
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  loopless : ∀ i, i ∉ N i
  step : ∀ i j, j ∈ N i → depth j ≤ depth i + 1
  core : ∀ c, depth (.inl (.inl c)) + 2 ≤ R
  layers : ∀ s, R ≤ depth (.inl (.inr s)) + 1 ∧ depth (.inl (.inr s)) ≤ R
  outside : ∀ e, R < depth (.inr e)

variable {C S E : Type}

abbrev Inner (g : ShellGraph C S E) := {i : C ⊕ S // g.depth (.inl i) < g.R}

abbrev Outer (g : ShellGraph C S E) := {o : S ⊕ E // g.R ≤ g.depth (away C o)}

theorem inner_neighbours (g : ShellGraph C S E) (i : Inner g) (e : E) :
    Sum.inr e ∉ g.N (.inl i.val) := by
  intro h
  exact (g.outside e).not_ge ((g.step _ _ h).trans i.property)

theorem outer_neighbours (g : ShellGraph C S E) (o : Outer g) (c : C) :
    Sum.inl (Sum.inl c) ∉ g.N (away C o.val) := by
  intro h
  have h₁ := g.step _ _ ((g.symm _ _).mp h)
  have h₂ := g.core c
  have h₃ := o.property
  omega


theorem away_injective (C : Type) : Function.Injective (away (S := S) (E := E) C) := by
  rintro (s | e) (t | f) h <;> simp_all [away]

/-- Interior updates and common updates exhaust the graph without overlap. -/
def shellEquiv (g : ShellGraph C S E) : (Inner g ⊕ Outer g) ≃ Vertex C S E :=
  Equiv.ofBijective (Sum.elim (fun i => .inl i.val) (fun o => away C o.val)) (by
    constructor
    · rintro (i | o) (j | p) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      · change Sum.inl i.val = away C p.val at h
        exact False.elim (i.property.not_ge (h.symm ▸ p.property))
      · change away C o.val = Sum.inl j.val at h
        exact False.elim (j.property.not_ge (h ▸ o.property))
      · exact congrArg Sum.inr (Subtype.ext (away_injective C h))
    · rintro ((c | s) | e)
      · have h := g.core c
        exact ⟨.inl ⟨.inl c, by omega⟩, rfl⟩
      · by_cases hs : g.depth (.inl (.inr s)) < g.R
        · exact ⟨.inl ⟨.inr s, hs⟩, rfl⟩
        · exact ⟨.inr ⟨.inl s, le_of_not_gt hs⟩, rfl⟩
      · exact ⟨.inr ⟨.inr e, (g.outside e).le⟩, rfl⟩)

theorem shell_sum [Fintype C] [Fintype S] [Fintype E] {V : Type} [AddCommMonoid V]
    (g : ShellGraph C S E) (f : Vertex C S E → V) :
    ∑ i, f i = (∑ i : Inner g, f (.inl i.val)) + (∑ o : Outer g, f (away C o.val)) := by
  rw [← (shellEquiv g).sum_comp f, Fintype.sum_sum_type]
  rfl


section Original
variable {A : Type} (δ : A → ℕ) (R : ℕ)

abbrev CoreAt := {v : A // δ v + 2 ≤ R}
abbrev LayersAt := {v : A // R ≤ δ v + 1 ∧ δ v ≤ R}
abbrev ExteriorAt := {v : A // R < δ v}
abbrev ChartSite := Vertex (CoreAt δ R) (LayersAt δ R) (ExteriorAt δ R)

/-- Classify the original sites by depth, keeping both shared layers. -/
def depthChart : ChartSite δ R ≃ A :=
  Equiv.ofBijective (Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val) (by
    constructor
    · rintro ((c | s) | e) ((c' | s') | e') h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
      · have h₁ := c.property
        have h₂ := s'.property
        change c.val = s'.val at h
        rw [h] at h₁
        omega
      · have h₁ := c.property
        have h₂ := e'.property
        change c.val = e'.val at h
        rw [h] at h₁
        omega
      · have h₁ := s.property
        have h₂ := c'.property
        change s.val = c'.val at h
        rw [h] at h₁
        omega
      · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)
      · have h₁ := s.property
        have h₂ := e'.property
        change s.val = e'.val at h
        rw [h] at h₁
        omega
      · have h₁ := e.property
        have h₂ := c'.property
        change e.val = c'.val at h
        rw [h] at h₁
        omega
      · have h₁ := e.property
        have h₂ := s'.property
        change e.val = s'.val at h
        rw [h] at h₁
        omega
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro v
      by_cases h : R < δ v
      · exact ⟨.inr ⟨v,h⟩, rfl⟩
      by_cases k : δ v + 2 ≤ R
      · exact ⟨.inl (.inl ⟨v,k⟩), rfl⟩
      · exact ⟨.inl (.inr ⟨v,by omega⟩), rfl⟩)

variable (N : A → Finset A)

def chartNbr (i : ChartSite δ R) : Finset (ChartSite δ R) :=
  (N (depthChart δ R i)).map (depthChart δ R).symm.toEmbedding

theorem chartNbr_iff (i j : ChartSite δ R) :
    j ∈ chartNbr δ R N i ↔ depthChart δ R j ∈ N (depthChart δ R i) := by
  rw [chartNbr, Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, (depthChart δ R).symm_apply_apply j⟩

/-- The shell data follow from any nonnegative integer depth whose change
along each edge is at most one. Empty regions are permitted. -/
def ShellGraph.ofDepth (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (ht : ∀ i j, j ∈ N i → δ j ≤ δ i + 1) :
    ShellGraph (CoreAt δ R) (LayersAt δ R) (ExteriorAt δ R) where
  R := R
  depth i := δ (depthChart δ R i)
  N := chartNbr δ R N
  symm i j := by rw [chartNbr_iff,chartNbr_iff,hs]
  loopless i := by rw [chartNbr_iff]; exact hl _
  step i j h := ht _ _ ((chartNbr_iff δ R N i j).mp h)
  core c := c.property
  layers s := s.property
  outside e := e.property

theorem graphField_chart (J h : ℝ) (i : ChartSite δ R) (x : Spin A) :
    graphField (chartNbr δ R N) J h i (x ∘ depthChart δ R) =
      graphField N J h (depthChart δ R i) x := by
  simp [graphField,chartNbr,Finset.sum_map]

/-- Relabelling the original graph preserves the entire Hamiltonian. -/
theorem graphEnergy_chart [Fintype A] [DecidableEq A] (J h : ℝ) (x : Spin A) :
    graphEnergy (chartNbr δ R N) J h (x ∘ depthChart δ R) = graphEnergy N J h x := by
  let e := depthChart δ R
  have hw (i j : ChartSite δ R) :
      neighborWeight (chartNbr δ R N) J i j = neighborWeight N J (e i) (e j) := by
    simp only [neighborWeight, chartNbr_iff, e]
  have hr (i : ChartSite δ R) :
      (∑ j, neighborWeight (chartNbr δ R N) J i j * spinSign ((x ∘ e) j)) =
      ∑ j, neighborWeight N J (e i) j * spinSign (x j) := by
    simp only [hw]
    exact e.sum_comp (fun j => neighborWeight N J (e i) j * spinSign (x j))
  have hb : isingBond (neighborWeight (chartNbr δ R N) J) (x ∘ e) (x ∘ e) =
      isingBond (neighborWeight N J) x x := by
    simp only [isingBond, hr]
    exact e.sum_comp (fun i => spinSign (x i) * ∑ j, neighborWeight N J i j * spinSign (x j))
  unfold graphEnergy isingEnergy
  rw [hb]
  exact congrArg (fun z => -isingBond (neighborWeight N J) x x / 2 - z)
    (e.sum_comp (fun i => h * spinSign (x i)))

/-- At each chart site, the actual energy lost in the original coordinates
equals the frequency computed from the spins in its chart neighbourhood. -/
theorem graphEnergy_loss_chart [Fintype A] [DecidableEq A] (J h : ℝ)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hl : ∀ i, i ∉ N i)
    (i : ChartSite δ R) (x : Spin A) :
    let v := depthChart δ R i
    graphEnergy N J h x - graphEnergy N J h (Function.update x v (!(x v))) =
      isingLoss (x v) (graphField (chartNbr δ R N) J h i (x ∘ depthChart δ R)) := by
  dsimp only
  rw [graphEnergy_flip N J h hs _ (hl _), graphField_chart]

end Original
end
end IsingStability.Stopped
