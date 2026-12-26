import PhaseSlice
import IterateFlow

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

open Filter Topology
variable {d r : ℕ} {J h β C c : ℝ}

def volume (d r : ℕ) : ℝ := (2*(r:ℝ)+3)^d

theorem vol_pos (d r : ℕ) : 0 < volume d r := by unfold volume; positivity

def OneBox (d : ℕ) (J h β : ℝ) : Prop :=
  ∃ r : ℕ, volume d r * cubeSpread d J h β r < 1

theorem vol_limit (d : ℕ) (C : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℕ => volume d r * (C * Real.exp (-c*(2*(r:ℝ)+1)))) atTop (𝓝 0) := by
  have ht := (Real.summable_pow_mul_exp_neg_nat_mul d hc).tendsto_atTop_zero
  have hq : Tendsto (fun r : ℕ => 2*r+3) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have hv := (ht.comp hq).mul_const (C * Real.exp (2*c))
  rw [zero_mul] at hv
  refine hv.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,volume]
  rw [mul_assoc, mul_left_comm _ C, ← Real.exp_add]
  congr 3
  ring

theorem single (h0 : PointCDR d (β*J) |β*h|) : OneBox d J h β := by
  obtain ⟨C,c,_,hc,he⟩ := h0
  simp only [cubeSpread_abs_scale] at he
  obtain ⟨r,h1,h2⟩ := (he.and ((vol_limit d C hc).eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨r,(mul_le_mul_of_nonneg_left h1 (vol_pos d r).le).trans_lt h2⟩

theorem one_of_weak (hw : MOWeakMixing d J h β) : OneBox d J h β := by
  obtain ⟨C,c,_,hc,he⟩ := (mo_weak_iff_gibbs d J h β).mp hw
  obtain ⟨r,h2⟩ := ((vol_limit d C hc).eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨r,(mul_le_mul_of_nonneg_left (he r) (vol_pos d r).le).trans_lt h2⟩

theorem half_exp {f : ℝ → ℝ} (hu : ∀ t, 0 ≤ t → f t ≤ 1) {T : ℝ}
    (hT : 0 < T) (hs : ∀ t, 0 ≤ t → f (t+T) ≤ f t / 2) :
    ∀ t, 0 ≤ t → f t ≤ 2 * Real.exp (-(Real.log 2 / T)*t) := by
  have he (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : f (t+n*T) ≤ (1/2:ℝ)^n := by
    induction n with
    | zero => simpa using hu t ht
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc,pow_succ]
      exact (hs _ (by positivity)).trans (by linarith)
  intro t ht
  have hz := he ⌊t/T⌋₊ _ (step_remainder T hT t ht).1
  rw [sub_add_cancel] at hz
  exact hz.trans (half_pow_floor T hT t)

end
end IsingStability.Stopped.Good
