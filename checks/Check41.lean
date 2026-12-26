import CutVolterra
import StoppedTest
open IsingStability IsingStability.Stopped
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false
#check torus_stopped_norm
#check torus_stopped_comparison
#check stopped_comparison_of_propagation
#check torus_stopped_of_volterra
#print CommonPropagation
#print CutVolterra
#print StoppedSumBounds
#check live_sum_eq
#check liveCoeff_box
#check one_lt_two_coefficient
#check torus_globalPinch_apply
#check torus_site_stop
#check chart_pinched_le
#check propMatrix_column_eq
#check propMatrix_column
#check propExp_hasSum
#check propExp_column
#check propExp_time_mono
#check cross_column
#check cross_column_card
#check volterra_comparison
#check common_of_volterra
#check speedTheta_half_tilt
#check path_contribution_four
#check path_contribution_one
#check StoppedSumBounds.finite_size
#check stopped_delta_quarter

example (T u : ℝ) (ht : 0 < T) :
    81 * (u + speedTheta 2 1 T) < 81 * (u + 2 * speedTheta 2 1 T) := by
  simpa [boxVol, halfLayer] using one_lt_two_coefficient 2 4 T u (by decide) ht

example (o : TorusSite 2 11) (T u : ℝ) (ht : 0 ≤ T) (hu : 0 ≤ u) :
    liveCoeff o 4 T u ≤ 25 * (u + speedTheta 2 1 T) := by
  simpa [boxVol, halfLayer] using liveCoeff_box o 4 T u (by decide) ht hu

example : halfLayer 4 = 1 ∧ halfLayer 5 = 2 ∧ halfLayer 6 = 2 := by decide

example (j : TorusSite 1 11) (O : Block (Spin (TorusSite 1 11))) (hO : O.IsHermitian) :
    stoppedSum (torusCutFlow (by decide) 4 1 0 0 0 0
      (fun (_ : Empty) (_ : TorusSite 1 11) => False) (fun a => a.elim)) 4 (3/16) O ≤
      liveCoeff j 4 (3/16) (uTorus 1 13 (by decide) 1 0 0 (3/16)) * totalX O +
        (((11^1 : ℕ) : ℝ)) * (speedTerm 1 (4-1) (3/16) * (2 * ‖O‖)) :=
  (torus_stopped_norm (b := 13) (by decide : 0 < 1) 4 (by decide) (by decide) (by decide)
    1 0 0 0 0 (fun (_ : Empty) _ => False) (fun a => a.elim)
    (by norm_num) le_rfl le_rfl le_rfl (fun a => a.elim) (3/16) (by norm_num) O hO j).1

example (j : TorusSite 1 11) (O : Block (Spin (TorusSite 1 11))) (hO : O.IsHermitian) :
    StoppedSumBounds (torusCutFlow (by decide) 4 1 0 0 0 0
      (fun (_ : Empty) (_ : TorusSite 1 11) => False) (fun a => a.elim)) 4 0
      (uTorus 1 13 (by decide) 1 0 0 0) O j (propRate 1 0 0) := by
  refine torus_stopped_of_volterra (b := 13) (by decide) 4 (by decide)
    (by decide) (by decide) 1 0 0 0 0 (fun (_ : Empty) _ => False) (fun a => a.elim)
    (by norm_num) le_rfl le_rfl le_rfl (fun a => a.elim) 0 le_rfl O hO
    (fun _ => 0) 0 (fun _ => le_rfl) le_rfl ?_ ?_ j
  · intro i
    simp [siteLoad]
  · intro c t ht k
    have he : t = 0 := le_antisymm ht.2 ht.1
    subst t
    refine ⟨0, HasTaggedIntegral.zero_time _, ?_⟩
    rw [torusCutFlow, chartEvolution, entryFlow_at_zero, add_zero]

example : speedTheta 1 (halfLayer 117) 1 ≤ Real.exp (-(propRate 1 0 0 + 2)*1) :=
  speedTheta_half_tilt 1 117 _ 1 (propRate_lower 1 0 0 le_rfl le_rfl) le_rfl
    (by norm_num [propRate])

example (j : TorusSite 2 11) : (geoBall j 2).card ≤ 25 :=
  geoBall_card_le j 2

example (j : TorusSite 2 11) (f : TorusSite 2 11 → ℝ) :
    (∑ c, ∑ k ∈ geoBall c 2, f k) = ((geoBall j 2).card : ℝ) * ∑ k, f k :=
  geoBall_sum_card j 2 f

example (f : TorusSite 2 11 → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ c, ∑ k ∈ geoBall c 4, f k) ≤ 81 * ∑ k, f k := by
  simpa only [show (2*4+1)^2 = (81:ℕ) from rfl, Nat.cast_ofNat] using geoBall_sum_le 4 f hf

example (o : TorusSite 2 11) (w : ℕ → ℝ) (f : TorusSite 2 11 → ℝ) :
    (∑ j, ∑ k ∈ geoBall j 2, w (torusDepth j k) * f k) =
      (∑ x ∈ geoBall o 2, w (torusDepth o x)) * ∑ k, f k :=
  geoBall_sum_profile o 2 w f

example (o : TorusSite 2 3) (f : TorusSite 2 3 → ℝ) :
    (∑ i : CoreAt (torusDepth o) 4, f i.val) = ∑ k ∈ geoBall o 2, f k :=
  core_sum_ball o 4 (by decide) f

example (o : TorusSite 2 3) (f : TorusSite 2 3 → ℝ) :
    (∑ i : CoreAt (torusDepth o) 0 ⊕ LayersAt (torusDepth o) 0,
      f (depthChart (torusDepth o) 0 (.inl i))) = ∑ k ∈ geoBall o 0, f k :=
  chart_ball_sum o 0 f

example {d L : ℕ} (hL : 3 ≤ L) (o : TorusSite d L) (R : ℕ) (hr : 4 ≤ R)
    (T u : ℝ) (O : Block (Spin (TorusSite d L))) :
    (∑ j : TorusSite d L, liveBudget (torusSpeedGeometry hL j R) T u (centerCore j R hr)
      (relabelBlock (torusChart j R).symm O)) =
      (∑ k ∈ geoBall o (R - 2), coreWeight d R T u (torusDepth o k)) * ∑ k, fullX k O := by
  simp_rw [torus_liveBudget_eq]
  exact geoBall_sum_profile o (R - 2) (coreWeight d R T u) (fun k => fullX k O)

example {C S E V : Type} [Fintype C] [Fintype S] [Fintype E] [Fintype V]
    [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]
    (e : Vertex C S E ≃ V) (g : ShellGraph C S E)
    (J h β κ : ℝ) (B : EndBlock (Spin E)) (hk : 0 ≤ κ) (hB : IsGKLS B)
    (t : ℝ) (O : Block (Spin V)) (i : C ⊕ S) :
    fullX (e (.inl i)) (chartEvolution e (cutGen g J h β κ B) t (globalPinch e O)) ≤
      fullQ (e (.inl i)) (chartEvolution e (cutGen g J h β κ B) t O) := by
  rw [chart_evolved_pinched_x]
  exact chart_pinched_le e g J h β κ B hk hB t O i

example {d L : ℕ} (j : TorusSite d L) (R : ℕ)
    (O : Block (Spin (TorusSite d L))) (σ : Spin (TorusSite d L)) :
    globalPinch (depthChart (torusDepth j) R) O σ σ = O σ σ := by
  rw [torus_globalPinch_apply, ite_eq_left (by simp)]

example {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    propExp M 0 = 1 := by simp [propExp]

example {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (t : ℝ) (ht : 0 ≤ t) (i : V) :
    1 ≤ propExp M t i i := by
  have h := propExp_time_mono M hM 0 t le_rfl ht i i
  simpa only [propExp, zero_smul, NormedSpace.exp_zero, Matrix.one_apply_eq] using h

example {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hc : ∀ j, ∑ i, M i j ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (j : V) : ∑ i, propExp M t i j ≤ Real.exp t := by
  simpa only [one_mul] using propExp_column M hM 1 zero_le_one hc t ht j

example {V : Type} [Fintype V] [DecidableEq V] (t : ℝ) (j : V) :
    ∑ i, propExp (0 : Matrix V V ℝ) t i j = 1 := by
  simp [propExp, Matrix.one_apply]

example : propRate 2 0 0 = 100 := by norm_num [propRate]

example {d L : ℕ} (hL : 3 ≤ L) (κ : ℝ) (j : TorusSite d L) :
    ∑ i, propMatrix κ (fun (_ : Empty) _ => False) (fun _ => 0) i j =
      2 * (2 + 2 * κ) * ((2*d+1 : ℕ) : ℝ)^2 := by
  rw [propMatrix_column_eq _ _ _ hL]
  simp [propRate, siteLoad]

example (j : TorusSite 1 3) :
    ∑ i, propMatrix 0 (fun (_ : Fin 2) _ => True) (fun _ => 1) i j = 48 := by
  rw [propMatrix_column_eq _ _ _ (by decide : 3 ≤ 3)]
  norm_num [propRate, siteLoad, TorusSite, Fintype.card_fun]
