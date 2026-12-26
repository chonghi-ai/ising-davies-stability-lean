import AuditClockFull

/-! # Geometric backward chains, with a skip alternative at every ring -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast

variable {A : Type} {s : Finset ℝ} {n : ℕ} (N : A → Finset A)

/-- A chronological subsequence followed in reverse. An earlier prefix may
always be chosen, so the same test controls every observation before the end. -/
def ancestor : {n : ℕ} → (Fin n → Toss A s) → A → A → Prop
  | 0, _, x, z => x = z
  | n+1, a, x, z => ancestor (n := n) (Fin.init a) x z ∨
      ∃ y ∈ N x, (a (Fin.last n)).1 = some x ∧ ancestor (n := n) (Fin.init a) y z

theorem ancestor_snoc (a : Fin n → Toss A s) (t : Toss A s) (x z : A) :
    ancestor N (Fin.snoc a t) x z ↔ ancestor N a x z ∨
    ∃ y ∈ N x, t.1 = some x ∧ ancestor N a y z := by
  rw [ancestor,Fin.init_snoc,Fin.snoc_last]

theorem ancestor_self (a : Fin n → Toss A s) (x : A) : ancestor N a x x := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact Or.inl (ih (Fin.init a))

theorem ancestor_prefix (a b : ClockRecord A s) (x z : A)
    (h : ancestor N (clockEncode s a.2) x z) :
    ancestor N (clockEncode s (clockConcat s a b).2) x z := by
  refine clockRecord_induction s (fun c => ancestor N (clockEncode s (clockConcat s a c).2)
    x z) ?_ ?_ b
  · rwa [clockConcat_empty]
  intro c ih i m
  rw [clockConcat_append,clockEncode_append,ancestor_snoc]
  exact Or.inl ih

variable (depth : A → ℕ) (k : ℕ)

def escapes (x : A) (a : Fin n → Toss A s) : Prop :=
  ∃ z, ancestor N a x z ∧ k ≤ depth z

theorem escapes_snoc (x : A) (t : Toss A s) (a : Fin n → Toss A s) :
    escapes N depth k x (scanWord true t a) ↔ escapes N depth k x a ∨
      ∃ y ∈ N x, t.1 = some x ∧ escapes N depth k y a := by
  change escapes N depth k x (Fin.snoc a t) ↔ _
  constructor
  · rintro ⟨z,h,hz⟩
    rcases (ancestor_snoc N a t x z).mp h with h|⟨y,hy,ht,ha⟩
    · exact Or.inl ⟨z,h,hz⟩
    · exact Or.inr ⟨y,hy,ht,z,ha,hz⟩
  rintro (⟨z,h,hz⟩|⟨y,hy,ht,z,h,hz⟩)
  · exact ⟨z,(ancestor_snoc N a t x z).mpr (Or.inl h),hz⟩
  · exact ⟨z,(ancestor_snoc N a t x z).mpr (Or.inr ⟨y,hy,ht,h⟩),hz⟩

theorem escapes_of_influence [DecidableEq A] (p : A → Spin A → ℝ)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (x : A) (a : Fin n → Toss A s) (he : exteriorInfluence s p depth k x a) :
    escapes N depth k x a := by
  induction n generalizing x with
  | zero =>
    obtain ⟨W,hW,b,hb⟩ := he
    exact ⟨x,rfl,le_of_not_gt fun h => hb (hW x h b)⟩
  | succ n ih =>
    by_cases h : depth x < k
    · rw [← Fin.snoc_init_self a] at he ⊢
      apply (escapes_snoc N depth k x _ _).mpr
      rcases exterior_step s p depth k N hl x h _ _ he with h'|⟨y,hy,ht,ha⟩
      · exact Or.inl (ih x _ h')
      · exact Or.inr ⟨y,hy,ht,ih y _ ha⟩
    exact ⟨x,ancestor_self N a x,le_of_not_gt h⟩

end ClockGrid
end
end IsingStability.Stopped

