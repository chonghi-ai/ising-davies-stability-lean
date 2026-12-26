import ClockLawPoisson

/-!
# Sandwiching an ambient observable

The two ambient runs, read in the chart, are a lawful local history
word by word. Therefore their event is between the universal and
existential finite-cylinder events on that same clock.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B V : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ V) (f : B ↪ V) (s : Finset ℝ) (p : A → Spin A → ℝ)
    (q : B → Spin B → ℝ) (depth : A → ℕ) (k : ℕ) (φ : A → B)
    (he : ∀ x, depth x < k → e x = f (φ x))
    (hl : ∀ x, depth x < k → ∀ τ, p x (τ ∘ φ) = q (φ x) τ)
include he hl

theorem projected_history {n : ℕ} (a : Fin n → Toss V s) :
    localHistory s p depth k (readClock e s ∘ a) (fun b => clockRun f s q a b ∘ φ) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    obtain ⟨⟨t,a⟩,rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Toss V s)).surjective a
    change localHistory _ _ _ _ (readClock e s ∘ Fin.snoc a t)
      (fun b => clockRun f s q (Fin.snoc a t) b ∘ φ)
    have hh : readClock e s ∘ Fin.snoc a t = Fin.snoc (readClock e s ∘ a) (readClock e s t) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
    rw [hh,localHistory_snoc]
    refine ⟨_,ih a,fun x hx b => ?_⟩
    change clockRun f s q (Fin.snoc a t) b (φ x) =
      heatRing p (clockSite e t.1) (Midpoint.mark s t.2.val) (clockRun f s q a b ∘ φ) x
    by_cases ht : t.1 = some (e x)
    · rw [clockRun_snoc,ht,clockSite_hit,he x hx,clockSite_hit]
      simp only [heatRing,Function.update_self,hl x hx]
    · rw [clockRun_skip f s q (φ x) t a (by rwa [← he x hx])]
      cases hv : clockSite e t.1 with
      | none => rfl
      | some y =>
        have hn : x ≠ y := by rintro rfl; exact ht ((clockSite_iff e _ _).mp hv)
        simp only [heatRing,Function.update_of_ne hn,Function.comp_apply]

theorem projected_cylinder_bounds (x : A) {n : ℕ} (a : Fin n → Toss V s) :
    cylinderResponse s p depth k x false n (readClock e s ∘ a) ≤
      eventFlag (clockDiff f s q (φ x) a) ∧
    eventFlag (clockDiff f s q (φ x) a) ≤
      cylinderResponse s p depth k x true n (readClock e s ∘ a) := by
  have h := projected_history e f s p q depth k φ he hl a
  simp only [cylinderResponse,Bool.false_eq_true,↓reduceIte]
  exact ⟨eventFlag_mono fun hw => hw _ h, eventFlag_mono fun hw => ⟨_,h,hw⟩⟩

variable [Fintype A] [Fintype B] [Fintype V]

theorem projected_cylinder_sandwich (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hq : ∀ i σ, q i σ ∈ s) (hm : ∀ i, Monotone (q i))
    (x : A) (t : ℝ) (ht : 0 ≤ t) :
    cylinderMean s p depth k x false t ≤ heatGap q t (φ x) ∧
      heatGap q t (φ x) ≤ cylinderMean s p depth k x true t := by
  let r := (Fintype.card V:ℝ)
  have : Nonempty V := ⟨e x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div,div_self hr.ne']
  have hw := tossMass_nonneg V s hs (by positivity : 0 ≤ 1/r) hsize
  have hc := clockState_poisson e s p depth k hs h1 r hr t x
  have hg := clockDiff_poisson f s q hs h1 hq hm r hr t (φ x)
  have hp := poisson_weight_nonneg (r*t) (mul_nonneg hr.le ht)
  have hb := fun {n : ℕ} (a : Fin n → Toss V s) =>
    projected_cylinder_bounds e f s p q depth k φ he hl x a
  rw [clockState_cylinder s p depth k hs h1,clockState_cylinder s p depth k hs h1]
  constructor
  · exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hb a).1 (wordMass_nonneg _ hw a)) (hp n)) (hc false) hg
  · exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hb a).2 (wordMass_nonneg _ hw a)) (hp n)) hg (hc true)

end
end IsingStability.Stopped

