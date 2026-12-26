import ProjectClockChart

/-!
# Restriction of local histories and comparison of events

The exterior trajectory in the larger window may be arbitrary, including
choices using the whole word. No compatibility of these choices is assumed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (s : Finset ℝ) (p : A → Spin A → ℝ) (q : B → Spin B → ℝ)
    (dA : A → ℕ) (dB : B → ℕ) (k l : ℕ)
    (hd : ∀ x, dA x < k → dB (e x) < l)
    (hp : ∀ x, dA x < k → ∀ σ, p x (σ ∘ e) = q (e x) σ)

omit [DecidableEq A] [DecidableEq B] in
theorem clockRead_identity : readClock (Function.Embedding.refl A) s = id := by
  funext t
  rcases t with ⟨_|i,m⟩
  · rfl
  · exact Prod.ext (clockSite_hit _ i) rfl

include hp in
theorem clockRead_update (i : Option B) (v : ℝ) (σ : Spin B)
    (x : A) (hx : dA x < k) :
    heatRing q i v σ (e x) = heatRing p (clockSite e i) v (σ ∘ e) x := by
  by_cases h : i = some (e x)
  · rw [h, clockSite_hit]
    simp only [heatRing,Function.update_self,hp x hx]
  have ha : heatRing q i v σ (e x) = σ (e x) := by
    cases i with
    | none => rfl
    | some j =>
      have hn : e x ≠ j := by rintro rfl; exact h rfl
      exact Function.update_of_ne hn _ _
  rw [ha]
  cases hv : clockSite e i with
  | none => rfl
  | some y =>
    have hn : x ≠ y := by rintro rfl; exact h ((clockSite_iff e _ _).mp hv)
    simp only [heatRing,Function.update_of_ne hn,Function.comp_apply]

include hd hp

theorem clockRead_history {n : ℕ} (a : Fin n → Toss B s)
    (U : Bool → Spin B) (hu : localHistory s q dB l a U) :
    localHistory s p dA k (readClock e s ∘ a) (fun b => U b ∘ e) := by
  induction n generalizing U with
  | zero => exact fun x hx b => hu _ (hd x hx) b
  | succ n ih =>
    rw [localHistory] at hu ⊢
    obtain ⟨W,hw,he⟩ := hu
    refine ⟨_,ih (Fin.init a) W hw,fun x hx b => ?_⟩
    exact (he _ (hd x hx) b).trans (clockRead_update e p q dA k hp _ _ _ x hx)

theorem clockRead_bounds (x : A) {n : ℕ} (a : Fin n → Toss B s) :
    cylinderResponse s p dA k x false n (readClock e s ∘ a) ≤
      cylinderResponse s q dB l (e x) false n a ∧
    cylinderResponse s q dB l (e x) true n a ≤
      cylinderResponse s p dA k x true n (readClock e s ∘ a) := by
  have h := clockRead_history e s p q dA dB k l hd hp a
  simp only [cylinderResponse,Bool.false_eq_true,↓reduceIte]
  exact ⟨eventFlag_mono fun ha U hu => ha _ (h U hu),
    eventFlag_mono fun ⟨U,hu,he⟩ => ⟨_,h U hu,he⟩⟩

variable [Fintype A] [Fintype B]

theorem clockRead_nested (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ s) (x : A) (t : ℝ) (ht : 0 ≤ t) :
    cylinderMean s p dA k x false t ≤ cylinderMean s q dB l (e x) false t ∧
    cylinderMean s q dB l (e x) true t ≤ cylinderMean s p dA k x true t := by
  let r := (Fintype.card B:ℝ)
  have : Nonempty B := ⟨e x⟩
  have hr : 0 < r := by unfold r; positivity
  have hsize : r * (1/r) ≤ 1 := by rw [mul_one_div,div_self hr.ne']
  have hw := tossMass_nonneg B s hs (by positivity : 0 ≤ 1/r) hsize
  have hsmall := clockState_poisson e s p dA k hs h1 r hr t x
  have hbig := clockState_poisson (Function.Embedding.refl B) s q dB l hs h1 r hr t (e x)
  simp only [clockRead_identity,Function.id_comp] at hbig
  have hn := poisson_weight_nonneg (r*t) (mul_nonneg hr.le ht)
  have hb := fun {n : ℕ} (a : Fin n → Toss B s) =>
    clockRead_bounds e s p q dA dB k l hd hp x a
  simp only [clockState_cylinder s p dA k hs h1,clockState_cylinder s q dB l hs h1]
  constructor
  · exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hb a).1 (wordMass_nonneg _ hw a)) (hn n)) (hsmall false) (hbig false)
  · exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hb a).2 (wordMass_nonneg _ hw a)) (hn n)) (hbig true) (hsmall true)

end
end IsingStability.Stopped

