import ClockLawSandwich

/-!
# Consistent charts for nested clock windows

On centred cubes of odd side the signed coordinate is unambiguous.
The comparison chart extends to the whole cube, not just its active ball.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev ClockCube (d R : ℕ) := TorusSite d (2*R+3)

def clockCentre (d R : ℕ) : ClockCube d R := fun _ => ⟨0,by omega⟩

variable {d R S T : ℕ}

theorem signedCoord_include (h : R ≤ S) (i : Fin (2*R+3)) :
    signedCoord (⟨0,by omega⟩ : Fin (2*S+3))
      (reduceCoord (by omega) (signedCoord ⟨0,by omega⟩ i)) =
      signedCoord ⟨0,by omega⟩ i := by
  let z := signedCoord (⟨0,by omega⟩ : Fin (2*R+3)) i
  have hz : -((2*R+3 : ℕ) : ℤ) < 2*z ∧ 2*z ≤ ((2*R+3 : ℕ) : ℤ) :=
    signedCoord_window _ _
  change signedCoord _ (reduceCoord _ z) = z
  unfold signedCoord
  dsimp only
  rw [reduceCoord_val _ _ (by omega)]
  split_ifs <;> omega

def clockInclude (d : ℕ) (h : R ≤ S) : ClockCube d R ↪ ClockCube d S where
  toFun := comparisonSite (by omega) (clockCentre d R)
  inj' := by
    intro x y he
    funext i
    have hv := congrArg (signedCoord (clockCentre d S i)) (congrFun he i)
    simp only [comparisonSite, clockCentre, signedCoord_include h] at hv
    exact signedCoord_injective _ hv

theorem clockInclude_centre (d : ℕ) (h : R ≤ S) :
    clockInclude d h (clockCentre d R) = clockCentre d S := by
  funext i
  change reduceCoord (b := 2*S+3) (by omega) (signedCoord (clockCentre d R i) (clockCentre d R i)) = _
  have he : signedCoord (clockCentre d R i) (clockCentre d R i) = 0 := by
    unfold signedCoord
    dsimp only
    split_ifs <;> omega
  rw [he]
  exact Fin.ext (by simp [reduceCoord,clockCentre])

theorem clockInclude_depth (h : R ≤ S) (x : ClockCube d R) :
    torusDepth (clockCentre d S) (clockInclude d h x) =
    torusDepth (clockCentre d R) x := by
  rw [torusDepth_signed, torusDepth_signed]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Int.natAbs (signedCoord_include h (x i))

theorem clockInclude_trans (h : R ≤ S) (k : S ≤ T) (x : ClockCube d R) :
    clockInclude d k (clockInclude d h x) = clockInclude d (h.trans k) x := by
  funext i
  exact congrArg (reduceCoord (b := 2*T+3) (by omega)) (signedCoord_include h (x i))

theorem clockInclude_prob (hRS : R ≤ S) (J h β : ℝ)
    (x : ClockCube d R) (hx : torusDepth (clockCentre d R) x < R+1)
    (σ : Spin (ClockCube d S)) :
    torusProb J h β x (σ ∘ clockInclude d hRS) =
      torusProb J h β (clockInclude d hRS x) σ :=
  comparison_prob_of_local (clockCentre d R) x R le_rfl (by omega) (by omega)
    J h β _ σ (fun _ _ => rfl)

theorem clockThresholds_sub {b c : ℕ} (d : ℕ) (hb : 3 ≤ b) (hc : 3 ≤ c) (J h β : ℝ) :
    heatThresholds (torusProb (d := d) (b := b) J h β) ⊆
      heatThresholds (torusProb (d := d) (b := c) J h β) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with h1 | hm
  · rw [h1]
    exact heatThresholds_one _
  obtain ⟨⟨i,σ⟩,_,rfl⟩ := Finset.mem_image.mp hm
  let j : TorusSite d c := fun _ => ⟨0,by omega⟩
  let φ : TorusSite d c → TorusSite d b := comparisonSite (by omega) j
  let τ := σ ∘ torusTranslation (φ j) i
  have he := comparison_prob_of_local j j 0 hc hb (by rw [torusDepth_self])
    J h β (τ ∘ φ) τ (fun _ _ => rfl)
  have htr := torusProb_translation (φ j) i J h β (φ j) σ
  rw [torusTranslation_here] at htr
  change torusProb J h β i σ ∈ _
  rw [← he.trans htr]
  exact heatThresholds_mem _ _ _

theorem clockThresholds_eq {b c : ℕ} (d : ℕ) (hb : 3 ≤ b) (hc : 3 ≤ c) (J h β : ℝ) :
    heatThresholds (torusProb (d := d) (b := b) J h β) =
      heatThresholds (torusProb (d := d) (b := c) J h β) :=
  Finset.Subset.antisymm (clockThresholds_sub d hb hc J h β) (clockThresholds_sub d hc hb J h β)

end
end IsingStability.Stopped

