import ProjectClockChart

/-! # Window-independent names for individual rings -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}


abbrev RingKey (d : ℕ) := (Fin d → ℤ) × ℕ

def latticeSite (x : ClockCube d R) : Fin d → ℤ :=
  fun k => signedCoord (clockCentre d R k) (x k)

theorem latticeSite_injective : Function.Injective (latticeSite (d := d) (R := R)) := by
  intro x y h
  exact funext fun k => signedCoord_injective _ (congrFun h k)

theorem latticeSite_include (hr : R ≤ U) (x : ClockCube d R) :
    latticeSite (clockInclude d hr x) = latticeSite x :=
  funext fun k => signedCoord_include hr (x k)

variable {A : Type} [DecidableEq A]

def prevRings (u : Fin n → A) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if j < i ∧ u j = u i then 1 else 0

theorem prevRings_lt {u : Fin n → A} {i j : Fin n} (h : i < j) (he : u i = u j) :
    prevRings u i < prevRings u j := by
  unfold prevRings
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact (h₂ ⟨h₁.1.trans h,h₁.2.trans he⟩).elim
    · exact Nat.zero_le _
    · exact le_rfl
  · simp [h,he]

/-- Number rings at each site starting from zero. -/
def ringKey (u : Fin n → ClockCube d R) : Fin n ↪ RingKey d where
  toFun i := (latticeSite (u i), prevRings u i)
  inj' := by
    intro i j h
    have e := latticeSite_injective (congrArg Prod.fst h)
    have h' : prevRings u i = prevRings u j := congrArg Prod.snd h
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact ((prevRings_lt hlt e).ne h').elim
    · exact he
    · exact ((prevRings_lt hgt e.symm).ne h'.symm).elim

end ClockGrid
end
end IsingStability.Stopped

