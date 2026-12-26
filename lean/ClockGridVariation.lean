import ClockGridReal

/-! # Spatial agreement and a finite bound on changes in compact time intervals -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

namespace Schedule
variable (S : Schedule d J h β)

def trim {R U : ℕ} (hr : R ≤ U) (z : Local d J h β U) : Local d J h β R :=
  (clockClip _ (clockInclude d hr) z.1,fun v i =>
    z.2 v ⟨clockInclude d hr i.val,clockInclude_active hr i.val i.property⟩)

theorem path_restrict {R U : ℕ} (hr : R ≤ U) (t : Seed) (x : Span) :
    S.path R t x = trim hr (S.path U t x) := by
  obtain ⟨r,h1,e1⟩ := S.path_germ R t x
  obtain ⟨u,h2,e2⟩ := S.path_germ U t x
  obtain ⟨q,hq,hq'⟩ := between_times x.property (lt_min h1 h2)
  rw [← e1 q hq (lt_min_iff.mp hq').1,← e2 q hq (lt_min_iff.mp hq').2]
  unfold localState
  rw [S.restrict hr]
  rfl

theorem path_order (R : ℕ) (t : Seed) {x y : Span} (hxy : x.val ≤ y.val) :
    (S.path R t x).1.1 ≤ (S.path R t y).1.1 ∧
    ((S.path R t x).1.1 = (S.path R t y).1.1 → S.path R t x = S.path R t y) := by
  rcases hxy.eq_or_lt with he|hlt
  · rw [show x = y from Subtype.ext he]
    exact ⟨le_rfl,fun _ => rfl⟩
  obtain ⟨r,h1,e1⟩ := S.path_germ R t x
  obtain ⟨s,h2,e2⟩ := S.path_germ R t y
  obtain ⟨q,hq,hq'⟩ := between_times x.property (lt_min h1 hlt)
  obtain ⟨u,hu,hu'⟩ := between_times y.property h2
  rw [← e1 q hq (lt_min_iff.mp hq').1,← e2 u hu hu']
  have hqu := stamp_mono.mp ((lt_min_iff.mp hq').2.trans hu)
  exact ⟨S.count_mono R t hqu.le,fun h => S.same h⟩

theorem path_variation (R : ℕ) (t : Seed) (T : Span) {n : ℕ} (u : ℕ → Span)
    (hu : ∀ i, i < n → (u i).val ≤ (u (i+1)).val)
    (hm : ∀ i, i < n → S.path R t (u i) ≠ S.path R t (u (i+1)))
    (hb : (u n).val ≤ T.val) :
    n ≤ (S.path R t T).1.1 := by
  have hv : n ≤ (S.path R t (u n)).1.1 := by
    clear hb
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h0 := ih (fun i hi => hu i (by omega)) (fun i hi => hm i (by omega))
      have h1 := S.path_order R t (hu n (Nat.lt_succ_self n))
      exact Nat.succ_le_of_lt (h0.trans_lt (lt_of_le_of_ne h1.1
        (fun e => hm n (Nat.lt_succ_self n) (h1.2 e))))
  exact hv.trans (S.path_order R t hb).1

theorem regular_sampling (hd : 0 < d) :
    Null (fun t => ∃ (R : ℕ) (q : Time), S.path R t (asSpan q) ≠ S.localState R t q) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → ∃ t : Seed,
      a ≤ t.val ∧ t.val ≤ b ∧ ∀ R q, S.path R t (asSpan q) = S.localState R t q := by
  have hn := S.exceptional_null hd
  constructor
  · intro ε hε
    obtain ⟨X,hX,u,w,hw,hs,hu,hc⟩ := hn ε hε
    refine ⟨X,hX,u,w,hw,hs,hu,?_⟩
    rintro t ⟨R,q,hq⟩
    exact hc t (by by_contra h; exact hq (S.path_match h R q))
  intro a b ha hab hb
  obtain ⟨t,ht,ht',he⟩ := hn.avoids ha hab hb
  exact ⟨t,ht,ht',S.path_match he⟩

end Schedule

end ClockGrid
end
end IsingStability.Stopped

