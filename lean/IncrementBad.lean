import IncrementCounts

/-! # Initial-boundary ambiguity for a word, adapting the one-step suffix bound -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B]
    (s : Finset ℝ) (e : A ↪ B) (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ)

def ambiguous (a : ClockRecord B s) : Prop :=
  ∃ i, exteriorInfluence s p depth k (e i) (clockEncode s a.2)

theorem ambiguous_bound
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : B → Finset B) (D : ℕ) (hD : 0 < D) (hdeg : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (m : ℕ) (hm : 1 ≤ m) (hbuf : ∀ i, depth (e i) + m ≤ k) (u : ℝ) (hu : 0 ≤ u) :
    (∑' a, clockRecordWeight s u a * eventFlag (ambiguous s e p depth k a)) ≤
      (Fintype.card A:ℝ) * (((D:ℝ)*u)^m / (m.factorial:ℝ) / (D:ℝ)) := by
  have hpos : 0 < (Fintype.card B : ℝ) := by positivity
  have hh := (massTest_sum (clockRecordWeight_one s B hs h1 hu).summable
    (clockRecordWeight_nonneg s hs hu) (fun a => eventFlag (ambiguous s e p depth k a))
    (fun _ => by unfold eventFlag; split <;> simp)).hasSum
  rw [sum_finite_fibers _ (fun a => mul_nonneg (clockRecordWeight_nonneg s hs hu a)
    (eventFlag_nonneg _))] at hh
  simp only [Fintype.sum_prod_type] at hh
  refine hasSum_le ?_ hh
    ((poisson_moment D m hm hD (Fintype.card B) u hpos).mul_left (Fintype.card A:ℝ))
  intro n
  refine le_trans ?_ (exposure_mean s e p depth k hs h1 N D hdeg hstep hl m hbuf u hu n)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  let a : ClockRecord B s := ⟨n,x,y⟩
  refine mul_le_mul_of_nonneg_left ?_ (clockRecordWeight_nonneg s hs hu a)
  change eventFlag (ambiguous s e p depth k a) ≤ clockExposure s e p depth k (clockEncode s a.2)
  by_cases he : ambiguous s e p depth k a
  · rw [eventFlag,ite_eq_left he]
    obtain ⟨i,hi⟩ := he
    rw [clockExposure,← show eventFlag (exteriorInfluence s p depth k (e i)
      (clockEncode s a.2)) = 1 from ite_eq_left hi]
    exact Finset.single_le_sum (f := fun j => eventFlag (exteriorInfluence s p depth k (e j)
      (clockEncode s a.2))) (fun _ _ => eventFlag_nonneg _) (Finset.mem_univ _)
  rw [eventFlag,ite_eq_right he]
  exact Finset.sum_nonneg fun _ _ => eventFlag_nonneg _

end ClockGrid
end
end IsingStability.Stopped
