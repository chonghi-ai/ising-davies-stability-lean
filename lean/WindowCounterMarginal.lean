import WindowCounterReset

/-!
# The empty clock word obstructs extension of an arbitrary witness

Any projection retaining all terminal spins must preserve the probability
of a plus spin at each retained position, starting from the upper copy.
An exterior reset makes this probability zero. At an active site the
empty word gives a strictly positive lower bound, at every finite time.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {s r : Finset ℝ} {p : A → Spin A → ℝ} {depth : A → ℕ}
    {k : ℕ} {x : A} {t y : ℝ} {q : ClockJoint A s}

def plusMass (i : A) (q : ClockJoint A s) (n : ℕ) : ℝ :=
  ∑ u, ∑ m, ∑ U, q n u m U * (if U true i then 1 else 0)

def PlusCompatible (e : A → B) (q : ClockJoint A s) (Q : ClockJoint B r) : Prop :=
  ∀ i, ∃ z, HasSum (plusMass i q) z ∧ HasSum (plusMass (e i) Q) z

theorem plusMass_reset (i : A) (q : ClockJoint A s) (n : ℕ) :
    plusMass i (resetLaw i q) n = 0 := by
  unfold plusMass
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro m _
  simpa [resetTerminal] using resetLaw_test i q n u m (fun U => if U true i then 1 else 0)

theorem WindowWitness.plusMass_empty (hq : WindowWitness s p depth k x t y q)
    (i : A) (hi : depth i < k) :
    plusMass i q 0 = Real.exp (-(Fintype.card A * t)) := by
  obtain ⟨hn,hm,hs,_⟩ := hq
  have e (u : Fin 0 → A) (m : Fin 0 → ↥s) :
      (∑ U, q 0 u m U * (if U true i then 1 else 0)) = Real.exp (-(Fintype.card A * t)) := by
    calc
      _ = ∑ U, q 0 u m U := by
        apply Fintype.sum_congr
        intro U
        rcases (hn 0 u m U).eq_or_lt with h | h
        · rw [← h,zero_mul]
        obtain ⟨_,_,hw⟩ := hs 0 u m U h
        have hu : U true i = true := hw i hi true
        simp [hu]
      _ = _ := by
        rw [(clockMarginals_iff s q t).mp hm]
        simp [orderedClockMass,cellProduct]
  simp only [plusMass,e]
  simp

theorem WindowWitness.plusMass_lb (hq : WindowWitness s p depth k x t y q)
    (i : A) (hi : depth i < k) {z : ℝ} (hz : HasSum (plusMass i q) z) :
    Real.exp (-(Fintype.card A * t)) ≤ z := by
  rw [← hq.plusMass_empty i hi]
  apply le_hasSum hz
  intro n _
  exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun m _ =>
    Finset.sum_nonneg (fun U _ => mul_nonneg (hq.1 n u m U) (by split <;> simp))))

theorem reset_incompatible (i : A) (q : ClockJoint A s) (e : A → B)
    {P : B → Spin B → ℝ} {D : B → ℕ} {K : ℕ} {X : B} {T Y : ℝ} {Q : ClockJoint B r}
    (hQ : WindowWitness r P D K X T Y Q) (hi : D (e i) < K) :
    ¬ PlusCompatible e (resetLaw i q) Q := by
  intro hc
  obtain ⟨z,hz,hZ⟩ := hc i
  have he := hQ.plusMass_lb (e i) hi hZ
  have hz' : z = 0 := hz.unique (by simpa only [funext (plusMass_reset i q)] using
    (hasSum_zero (β := ℕ) (α := ℝ)))
  exact (Real.exp_pos _).not_ge (he.trans_eq hz')

end
end IsingStability.Stopped
