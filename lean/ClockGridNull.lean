import ClockGridRegular

/-! # Countably many exceptional intervals and exact upper bounds -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

def Cover (E : Seed → Prop) (ε : ℝ) : Prop :=
  ∃ X : Type, Countable X ∧ ∃ a w : X → ℝ, (∀ x, 0 ≤ w x) ∧ Summable w ∧
    (∑' x, w x) ≤ ε ∧ ∀ t, E t → ∃ x, t.val ∈ Set.Ico (a x) (a x + w x)

def Null (E : Seed → Prop) : Prop := ∀ ε : ℝ, 0 < ε → Cover E ε

theorem null_any {I : Type} [Nonempty I] [Countable I] {E : I → Seed → Prop}
    (hn : ∀ i, Null (E i)) : Null (fun t => ∃ i, E i t) := by
  intro ε hε
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  have hs (n : ℕ) := hn (f n) (ε/2/2^n) (by positivity)
  unfold Cover at hs
  choose X hx a w hw hsum hle hc using hs
  let W : (Σ n, X n) → ℝ := fun y => w y.1 y.2
  have h0 : ∀ y, 0 ≤ W y := fun y => hw _ _
  have h1 : Summable (fun n => ∑' y, w n y) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg (hw n)) hle (hasSum_geometric_two' ε).summable
  have h2 := (summable_sigma_of_nonneg h0).mpr ⟨hsum,h1⟩
  refine ⟨_,by infer_instance,fun y => a y.1 y.2,W,h0,h2,?_,?_⟩
  · rw [h2.tsum_sigma]
    exact (h1.tsum_le_tsum hle (hasSum_geometric_two' ε).summable).trans_eq
      (hasSum_geometric_two' ε).tsum_eq
  rintro t ⟨i,hi⟩
  obtain ⟨n,rfl⟩ := hf i
  obtain ⟨x,hx'⟩ := hc n t hi
  exact ⟨⟨n,x⟩,hx'⟩

theorem cover_outside (T : Tower) (n : ℕ) {X : Type} (f : T.A n → X) (x : X)
    (E : Seed → Prop) (hE : ∀ t, E t → f (T.draw n t) ≠ x)
    {ε : ℝ} (hε : 1 - pushMass f (T.wt n) x ≤ ε) : Cover E ε := by
  classical
  let b := T.part n
  let w (u : T.A n) := T.wt n u - T.wt n u * if f u = x then (1:ℝ) else 0
  have hs : HasSum w (1 - pushMass f (T.wt n) x) :=
    (T.total n).sub (pushMass_indicator _ _ (T.total n).summable _)
  refine ⟨_,T.count n,b.lo,w,?_,hs.summable,hs.tsum_eq.le.trans hε,?_⟩
  · intro u
    by_cases hu : f u = x
    · simp [w,hu]
    simpa [w,hu] using T.pos n u
  intro t ht
  refine ⟨T.draw n t,?_⟩
  rw [show w (T.draw n t) = T.wt n (T.draw n t) by simp [w,hE t ht]]
  exact (b.draw_iff t _).mp rfl

end ClockGrid
end
end IsingStability.Stopped

