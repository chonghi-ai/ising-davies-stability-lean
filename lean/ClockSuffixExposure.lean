import ClockConcatCubes

/-! # Suffix exposure from arbitrary intermediate spins -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (s : Finset ℝ) (e : A ↪ B) (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ)
    {n : ℕ}

/-- The middle spin is arbitrary, and only its active part is prescribed. -/
def suffixInfluence (x : B) (a : Fin n → Toss B s) : Prop :=
  ∃ W Y : Bool → Spin B, (∀ i, depth i < k → ∀ b, Y b i = W b i) ∧ ∃ U, clockFollow s p depth k Y a U ∧
    ∃ b, U b x ≠ heatRun p s a (W b) x

def suffixExposure (a : Fin n → Toss B s) : ℝ :=
  ∑ i : A, eventFlag (suffixInfluence s p depth k (e i) a)

omit [Fintype B] in
theorem suffix_step (N : B → Finset B)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (x : B) (hx : depth x < k) (t : Toss B s) (a : Fin n → Toss B s)
    (he : suffixInfluence s p depth k x (scanWord true t a)) :
    suffixInfluence s p depth k x a ∨
      ∃ y ∈ N x, t.1 = some x ∧ suffixInfluence s p depth k y a := by
  obtain ⟨I,Y,hY,U,hU,b,hb⟩ := he
  rw [show scanWord true t a = Fin.snoc a t by rfl] at hU hb
  rw [clockFollow,Fin.init_snoc,Fin.snoc_last] at hU
  obtain ⟨W,hW,hw⟩ := hU
  rw [hw x hx b, heatRun_snoc] at hb
  by_cases ht : t.1 = some x
  · right
    by_contra h
    have ha : ∀ y ∈ N x, W b y = heatRun p s a (I b) y := by
      intro y hy
      by_contra hn
      exact h ⟨y,hy,ht,I,Y,hY,W,hW,b,hn⟩
    have hp := hl x _ _ ha
    apply hb
    simp only [ht,heatRing,Function.update_self,hp]
  · left
    refine ⟨I,Y,hY,W,hW,b,?_⟩
    cases hv : t.1 with
    | none => rw [hv] at hb; exact hb
    | some y =>
      have hn : x ≠ y := by rintro rfl; exact ht hv
      rw [hv] at hb
      simp only [heatRing, Function.update_of_ne hn] at hb
      exact hb

variable [Nonempty B]
theorem suffix_exposure_mean
    (hs : ∀ u ∈ s, u ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (N : B → Finset B) (D : ℕ) (hdeg : ∀ x, (N x).card ≤ D)
    (hstep : ∀ x y, y ∈ N x → depth y ≤ depth x + 1)
    (hl : ∀ x, ∀ σ τ, (∀ y ∈ N x, σ y = τ y) → p x σ = p x τ)
    (m : ℕ) (hm : ∀ i, depth (e i) + m ≤ k) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∑ u : Fin n → B, ∑ v : Fin n → ↥s, orderedClockMass B t n * cellProduct s v *
      suffixExposure s e p depth k (clockEncode s (u,v))) ≤
    (Fintype.card A:ℝ) * (poissonWeight (Fintype.card B*t) n *
      speedBin D true n m (1/(Fintype.card B:ℝ))) := by
  have hr : 0 < (Fintype.card B:ℝ) := by positivity
  have hsize : (Fintype.card B:ℝ) * (1/(Fintype.card B:ℝ)) ≤ 1 := by
    rw [mul_one_div,div_self hr.ne']
  have ht' : 0 ≤ poissonWeight (Fintype.card B*t) n := by
    unfold poissonWeight
    positivity
  rw [clockEncode_average s t (suffixExposure s e p depth k),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ht'
  simp only [suffixExposure,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (i : A) :
      wordEvent (tossMass B s (1/(Fintype.card B:ℝ))) n
          (suffixInfluence s p depth k (e i)) ≤
        speedBin D true n m (1/(Fintype.card B:ℝ)) := by
    refine local_escape_binomial s id (fun x {_} => suffixInfluence s p depth k x)
      hs h1 _ (by positivity) hsize N depth D k hdeg hstep ?_ ?_ n m (e i) (hm i)
    · rintro x hx a ⟨W,Y,hY,U,hU,b,hb⟩
      exact hb ((show U = Y from hU) ▸ hY x hx b)
    · exact fun {_} => suffix_step s p depth k N hl
  apply (Finset.sum_le_sum (fun i _ => hh i)).trans
  simp

end
end IsingStability.Stopped


