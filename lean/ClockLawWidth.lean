import WindowCylinder

/-!
# A single exterior event controls the width of the interval

Take any two legal responses to the same clock word. Their distance
is at most one if the exterior matters and zero otherwise. This gives
one path bound even for the two endpoints, without adding two errors.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Window
variable {A : Type} [DecidableEq A] (s : Finset ℝ)
    (p : A → Spin A → ℝ) (depth : A → ℕ) (k : ℕ) (x : A)
    (z w : ∀ n : ℕ, (Fin n → Toss A s) → ℝ)

theorem clockResponse_width (hz : LocalResponse s p depth k x z)
    (hw : LocalResponse s p depth k x w) (n : ℕ) (a : Fin n → Toss A s) :
    |z n a - w n a| ≤ eventFlag (exteriorInfluence s p depth k x a) := by
  by_cases he : exteriorInfluence s p depth k x a
  · rw [show eventFlag (exteriorInfluence s p depth k x a) = 1 from ite_eq_left he]
    obtain ⟨⟨hl,hu⟩,_⟩ := hz n a
    obtain ⟨⟨hl',hu'⟩,_⟩ := hw n a
    rw [abs_le]
    constructor <;> linarith
  · have h0 : eventFlag (exteriorInfluence s p depth k x a) = 0 := ite_eq_right he
    have h := response_discrepancy s p depth k x z hz n a
    have h' := response_discrepancy s p depth k x w hw n a
    rw [h0,abs_nonpos_iff,sub_eq_zero] at h h'
    rw [h0,h,h',sub_self,abs_zero]

variable [Fintype A]

theorem markedWindow_width (t y y' : ℝ)
    (hy : MarkedWindow s p depth k x t y) (hy' : MarkedWindow s p depth k x t y')
    (ht : 0 ≤ t) (hk : 1 ≤ k)
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : A → Finset A) (D : ℕ) (hD : 0 < D) (hdegree : ∀ i, (N i).card ≤ D)
    (hstep : ∀ u v, v ∈ N u → depth v ≤ depth u + 1)
    (hl : ∀ i, ∀ σ τ, (∀ j ∈ N i, σ j = τ j) → p i σ = p i τ)
    (hx : depth x = 0) :
    |y-y'| ≤ ((D:ℝ)*t)^k / (k.factorial:ℝ) / (D:ℝ) := by
  obtain ⟨z,hz,hm⟩ := hy
  obtain ⟨w,hw,hm'⟩ := hy'
  let r := (Fintype.card A:ℝ)
  have : Nonempty A := ⟨x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div, div_self hr.ne']
  have ha := tossMass_nonneg A s hs (by positivity : 0 ≤ 1/r) hsize
  refine poisson_gap_bound D k hk hD r t hr ht (wordResponse s z (1/r))
    (wordResponse s w (1/r)) y y' hm hm' ?_
  intro n
  refine le_trans ?_ (exterior_binomial s p depth k hs h1 (1/r) (by positivity)
    hsize N D hdegree hstep hl n x hx)
  unfold wordResponse wordEvent
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hm0 := wordMass_nonneg _ ha a
  rw [← mul_sub, abs_mul, abs_of_nonneg hm0]
  exact mul_le_mul_of_nonneg_left (clockResponse_width s p depth k x z w hz hw n a) hm0

end Window

theorem finiteGraphic_width {d : ℕ} (hd : 0 < d) (J h β : ℝ)
    (t : ℝ) (ht : 0 ≤ t) (R : ℕ) :
    finiteGraphic d J h β true t R - finiteGraphic d J h β false t R ≤
      (2*(d:ℝ))^R * t^(R+1) / ((R+1).factorial:ℝ) := by
  let b := 2*R+3
  let x : TorusSite d b := fun _ => ⟨0,by unfold b; omega⟩
  let p := torusProb (d := d) (b := b) J h β
  let s := heatThresholds p
  have hs := heatThresholds_bounds p (torusProb_mem J h β)
  have h1 := heatThresholds_one p
  have hw (B : Bool) := cylinder_window s p (torusDepth x) (R+1) x hs h1 B t ht
  refine (le_abs_self _).trans ((markedWindow_width s p (torusDepth x) (R+1) x t _ _
    (hw true) (hw false) ht (Nat.succ_pos _) hs h1 torusNbr (2*d) (by positivity)
    (fun i => (torusNbr_card (by unfold b; omega) i).le) (torusDepth_step x) ?_
    (torusDepth_self x)).trans_eq ?_)
  · intro i σ τ ha
    have he : (∑ j ∈ torusNbr i, spinSign (σ j)) = ∑ j ∈ torusNbr i, spinSign (τ j) :=
      Finset.sum_congr rfl fun j hj => congrArg spinSign (ha j hj)
    simp only [p,torusProb,graphField,he]
  · rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_succ (2*(d:ℝ))]
    field_simp

end
end IsingStability.Stopped

