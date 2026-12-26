import ClockGridInsert

/-! # A cofinal sequence of finite rational grids and growing spatial windows -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

abbrev Time := {q : ℚ // 0 ≤ q}
def asSpan (q : Time) : Span := ⟨(q.val : ℝ), by exact_mod_cast q.property⟩

structure Schedule (d : ℕ) (J h β : ℝ) where
  list : ℕ → List Span
  ok : ∀ n, valid (list n)
  next : ∀ n, Refines d J h β (list (n+1)) (list n)
  cover : ∀ q : Time, ∃ n, seen (asSpan q) (list n)

theorem schedules (hd : 0 < d) (J h β : ℝ) : Nonempty (Schedule d J h β) := by
  let _ : Nonempty Time := ⟨⟨0,le_rfl⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Time
  let A := {l : List Span // valid l}
  have e (n : ℕ) (l : A) : ∃ k : A, seen (asSpan (f n)) k.val ∧
      Nonempty (Refines d J h β k.val l.val) := by
    obtain ⟨k,hk,hq,hp⟩ := insert_time hd J h β (asSpan (f n)) l.val l.property
    exact ⟨⟨k,hk⟩,hq,hp⟩
  let a : ℕ → A := Nat.rec ⟨[],trivial⟩ (fun n l => (e n l).choose)
  have hn (n) : seen (asSpan (f n)) (a (n+1)).val ∧
      Nonempty (Refines d J h β (a (n+1)).val (a n).val) := (e n (a n)).choose_spec
  refine ⟨fun n => (a n).val,fun n => (a n).property,fun n => (hn n).2.some,fun q => ?_⟩
  obtain ⟨n,rfl⟩ := hf q
  exact ⟨n+1,(hn n).1⟩

namespace Schedule
variable (S : Schedule d J h β)

abbrev history (n : ℕ) := past d J h β (S.list n)

def tower : Tower where
  A n := (S.history n).Atom n
  count n := (S.history n).count _
  wt n := (S.history n).mass n
  pos n := (S.history n).nonneg _
  total n := (S.history n).total _
  down n := (S.next n).read n ∘ (S.history (n+1)).clip n (n+1) (Nat.le_succ n)
  push n := by
    rw [← pushMass_trans _ _ _ ((S.history _).total _).summable,
      (S.history (n+1)).project]
    exact (S.next n).push n

theorem reach {t : Span} {n m : ℕ} (ht : seen t (S.list n)) (hnm : n ≤ m) :
    seen t (S.list m) := by
  induction m,hnm using Nat.le_induction with
  | base => exact ht
  | succ m _ ih => exact (S.next m).old t ih

theorem cofinal (R : ℕ) (q : Time) :
    ∀ᶠ n in atTop, R ≤ n ∧ seen (asSpan q) (S.list n) := by
  obtain ⟨k,hk⟩ := S.cover q
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop k] with n hr hn
  exact ⟨hr,S.reach hk hn⟩
end Schedule

end ClockGrid
end
end IsingStability.Stopped

