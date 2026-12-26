import Uniform48
set_option autoImplicit false
noncomputable section
open IsingStability.Stopped IsingStability.Stopped.Family48
open IsingStability.Stopped.ClockGrid.Schedule.Origin

variable {F : Set Model} {d : ℕ} {κ : ℝ} {kc : ENNReal}

example (hk : 0 ≤ κ) (h : Stable d κ F) : Rapid d κ F := stable_rapid hk h

example (hk : 0 ≤ κ) (h : Stable d κ F) :
    ∃ a : ℝ, 0 < a ∧ ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L →
      gibbsHalfTime d m.J m.h m.β κ L ≤ polyTime d L a 1 := stable_log hk h

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Stable d κ F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m ∈ F, ∀ t : ℝ, 0 ≤ t →
      atTime hd m.hJ.le m.hb m.h t ≤ C * Real.exp (-c*t) := stable_physical hd hk h

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Stable d κ F) : Relax d F := stable_relax hd hk h

example (hd : 0 < d) : Physical hd F ↔ Relax d F := physical_iff hd

example (h : Stable d κ F) (M : ℝ) (hM : 0 < M) :
    ∃ e C c : ℝ, 0 < e ∧ 0 < C ∧ 0 < c ∧ ∀ m ∈ F, ∀ L : ℕ, 3 ≤ L →
      AllPerturbations d L m.J m.h m.β κ e M (C * ((L^d : ℕ) : ℝ)) c := by
  obtain ⟨e,C,c,he,hC,hc,hu⟩ := h M hM
  exact ⟨e,C,c,he,hC,hc,fun m hm L hL => hu m hm L hL e he.le le_rfl⟩

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F) : HalfTest d F :=
  half_test hd hk h

example (hk : 0 ≤ κ) (h : Rapid d κ F) :
    ∃ t : ℝ, 0 < t ∧ ∀ m ∈ F, uTorus d 3 le_rfl m.J m.h m.β t ≤ 1/2 :=
  rapid_half_three hk h

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F)
    (m : Model) (hm : m ∈ F) : StableForAllBudgets d m.J m.h m.β κ :=
  closure_stable hd hk h m (mem_gap_closure d hm)

example (hd : 0 < d) (hk : 0 ≤ κ) (h : Relax d F ∨ Rapid d κ F)
    {x : ℝ} (hx : (x,(0:ℝ)) ∈ closure (imageKH F)) :
    StableForAllBudgets d 1 0 x κ :=
  closure_stable hd hk h ⟨1,0,x,zero_lt_one,closure_K_nonneg hx⟩ (zero_limits d F x (closure_K_nonneg hx) hx)

example (hd : 0 < d) (hk : 0 ≤ κ) (hs : ZeroNecessary d κ kc) (hp : PolarBound d F) :
    Characterization d κ kc F ↔ (Region d kc F → Stable d κ F) :=
  reduce_iff hd hk hs (zero_limits d F) hp

example (hd : 0 < d) (hk : 0 ≤ κ) (hs : ZeroNecessary d κ kc)
    (hp : PolarBound d F) (h : Rapid d κ F)
    {x : ℝ} (hx : kc ≤ ENNReal.ofReal x) :
    (x,(0:ℝ)) ∉ closure (imageKH F) :=
  fun hmem => hx.not_gt ((necessary_region hd hk hs (zero_limits d F) hp (.inr h)).1 x hmem)

example (h : Bounded d F) : Region d ⊤ F := region_top_iff.mpr h

example (M : ℝ) : Region 1 ⊤ {m | K m ≤ M} := region_line (K₀ := M) (fun _ h => h)

example (hc : 0 < kc) : Region 2 kc (ray 1 4) :=
  (region_ray_iff (by decide) hc zero_lt_one 4).mpr (by norm_num)

example (hc : 0 < kc) : Region 2 kc (ray 1 (-4)) :=
  (region_ray_iff (by decide) hc zero_lt_one (-4)).mpr (by norm_num)

example (hc : 0 < kc) : ¬ Region 2 kc (ray 1 (-3)) := by
  rw [region_ray_iff (by decide) hc zero_lt_one]
  norm_num

example : ¬ Region 1 ⊤ (ray 1 0) := by
  rw [region_ray_iff (by decide) (by simp) zero_lt_one]
  norm_num

example (hc : 0 < kc) (T : ℝ) : Region 2 kc {m | m ∈ ray 1 (-3) ∧ m.β ≤ T} :=
  region_ray_truncated 2 hc (J := 1) (h := -3) (T := T) (by norm_num)
    (fun _ hm => hm.1) (fun _ hm => hm.2)

example (hc : 0 < kc) (a : AllFamilies 2 κ kc) :
    Stable 2 κ (ray 1 (-4)) := (ray_lift (by decide) hc a zero_lt_one (-4)).mpr (by norm_num)

example (a : AllFamilies 1 κ ⊤) : Stable 1 κ {m | K m ≤ 0} := line_lift a 0 le_rfl

end
