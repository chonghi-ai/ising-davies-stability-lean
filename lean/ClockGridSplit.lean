import ClockGridCell

/-! # Refining a partition by the atoms in each fibre -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid

structure Bins {X : Type} (p : X → ℝ) (c : ℝ) where
  lo : X → ℝ
  bounds : ∀ x, 0 ≤ lo x ∧ lo x + p x ≤ c
  hit : ∀ t, 0 ≤ t → t < c → ∃! x, lo x ≤ t ∧ t < lo x + p x

variable {X Y : Type} {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

def bins [Countable X] (hp : Summable p) (hn : 0 ≤ p) (he : ∑' x, p x = c) : Bins p c := by
  let f := (Countable.exists_injective_nat X).choose
  have hf : Function.Injective f := (Countable.exists_injective_nat X).choose_spec
  refine ⟨fun x => below p f (f x),fun x => ?_,fun t ht hu => ?_⟩
  · refine ⟨tsum_nonneg fun y => by split <;> [exact hn y; exact le_rfl],?_⟩
    rw [← below_hit p f hp hf x]
    exact (below_le p f _ hp hn).trans_eq he
  obtain ⟨x,hx⟩ := below_surj p f hp hn hf t ht (by rwa [he])
  refine ⟨x,hx,fun y hy => hf (le_antisymm ?_ ?_)⟩
  · by_contra! h
    have h' := below_mono p f hp hn (Nat.succ_le_of_lt h)
    rw [below_hit p f hp hf x] at h'
    exact hx.2.not_ge (h'.trans hy.1)
  by_contra! h
  have h' := below_mono p f hp hn (Nat.succ_le_of_lt h)
  rw [below_hit p f hp hf y] at h'
  exact hy.2.not_ge (h'.trans hx.1)

variable (b : Bins p c) (g : Y → X)
    (v : ∀ x : X, Bins (fun y : {y // g y = x} => q y.val) (p x))

def slot (y : Y) := b.lo (g y) + (v (g y)).lo ⟨y,rfl⟩

theorem slot_fibre (x : X) (y : {y // g y = x}) :
    slot b g v y.val = b.lo x + (v x).lo y := by
  obtain ⟨y,rfl⟩ := y
  rfl

theorem slot_inside (y : Y) : b.lo (g y) ≤ slot b g v y ∧
    slot b g v y + q y ≤ b.lo (g y) + p (g y) := by
  have h := (v (g y)).bounds ⟨y,rfl⟩
  exact ⟨le_add_of_nonneg_right h.1, (add_assoc _ _ _).le.trans (add_le_add_right h.2 _)⟩

def refineBins : Bins q c := by
  refine ⟨slot b g v,fun y => ?_,fun t ht hu => ?_⟩
  · exact ⟨((b.bounds _).1.trans (slot_inside b g v y).1),
      ((slot_inside b g v y).2.trans (b.bounds _).2)⟩
  obtain ⟨x,hx,unique⟩ := b.hit t ht hu
  obtain ⟨y,hy,huniq⟩ := (v x).hit (t-b.lo x) (sub_nonneg.mpr hx.1) (by linarith [hx.2])
  refine ⟨y.val,?_,fun z hz => ?_⟩
  · dsimp only
    rw [slot_fibre b g v x y, add_assoc]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hf := slot_inside b g v z
  have hz' := unique (g z) ⟨hf.1.trans hz.1,hz.2.trans_le hf.2⟩
  let w : {z // g z = x} := ⟨z,hz'⟩
  have e : slot b g v z = b.lo x + (v x).lo w := slot_fibre b g v x w
  dsimp only at hz
  rw [e,add_assoc] at hz
  suffices he : w = y from congrArg Subtype.val he
  apply huniq
  exact ⟨by linarith [hz.1],by change t - b.lo x < (v x).lo w + q z; linarith [hz.2]⟩

end ClockGrid
end
end IsingStability.Stopped

