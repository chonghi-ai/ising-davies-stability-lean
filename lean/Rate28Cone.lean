import Rate28Local
import Sweep28Projection

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
variable {o j : TorusSite d L} {n c : ℕ} {f : Obs d L}

include hl
theorem in_layer (hi : n+1 < torusDepth o j)
    (l : List (TorusSite d L)) (hs : ∀ i ∈ l, shade i = c) (hf : Local (band o n c) f) :
    Local (band o n c) (sweep J β l f) ∧ ip J β (sweep J β l f) (obs j) = ip J β f (obs j) := by
  induction l generalizing f with
  | nil => exact ⟨hf,rfl⟩
  | cons i l ih =>
    have hu := band_update J β hl (hs i (by simp)) hf
    obtain ⟨h₁,h₂⟩ := ih (fun k hk => hs k (by simp [hk])) hu
    refine ⟨h₁,h₂.trans ?_⟩
    by_cases h : i = j
    · subst i
      rw [fixed_of_local J β hf (show ¬band o n c j by unfold band near; omega)]
    · rw [P_symm hl, fixed_of_local J β (local_obs (S := fun k => k = j) rfl) h]

theorem one_layer (hi : n+1 < torusDepth o j)
    (l : List (TorusSite d L)) (hs : ∀ i ∈ l, shade i = c) (hf : Local (near o n) f) :
    Local (near o (n+1)) (sweep J β l f) ∧ ip J β (sweep J β l f) (obs j) = ip J β f (obs j) := by
  obtain ⟨h₁,h₂⟩ := in_layer hl J β hi l hs (hf.mono fun _ h => Or.inl h)
  exact ⟨h₁.mono fun _ h => h.elim (fun h => Nat.le_succ_of_le h) And.left,h₂⟩

theorem six_layers (hi : n+6 < torusDepth o j) (hf : Local (near o n) f) :
    Local (near o (n+6)) (B J β (scan d L) f) ∧
    ip J β (B J β (scan d L) f) (obs j) = ip J β f (obs j) := by
  have h (k : ℕ) : ∀ i ∈ layer d L k, shade i = k := fun i => (mem_layer i k).mp
  have g (k : ℕ) : ∀ i ∈ (layer d L k).reverse, shade i = k :=
    fun i hi => h k i (List.mem_reverse.mp hi)
  obtain ⟨h1,e1⟩ := one_layer hl J β (j := j) (by omega) _ (h 0) hf
  obtain ⟨h2,e2⟩ := one_layer hl J β (j := j) (by omega) _ (h 1) h1
  obtain ⟨h3,e3⟩ := one_layer hl J β (j := j) (by omega) _ (h 2) h2
  obtain ⟨h4,e4⟩ := one_layer hl J β (j := j) (by omega) _ (g 2) h3
  obtain ⟨h5,e5⟩ := one_layer hl J β (j := j) (by omega) _ (g 1) h4
  obtain ⟨h6,e6⟩ := one_layer hl J β (j := j) (by omega) _ (g 0) h5
  simp only [B,scan,List.reverse_append,sweep_append]
  exact ⟨h6,e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1))))⟩

theorem propagate (h : 6*n < torusDepth o j) :
    Local (near o (6*n)) ((B J β (scan d L))^[n] (obs o)) ∧
    ip J β ((B J β (scan d L))^[n] (obs o)) (obs j) = corr J β o j := by
  induction n with
  | zero => exact ⟨near_obs o, ip_obs J β o j⟩
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨hn,en⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨ha,ea⟩ := six_layers hl J β h hn
    exact ⟨ha,ea.trans en⟩

theorem affine_layer (hi : n+6 < torusDepth o j) (hf : Local (near o n) f) :
    Local (near o (n+6)) (C J β (scan d L) f) ∧
    ip J β (C J β (scan d L) f) (obs j) = (2/rho d L J β-1) * ip J β f (obs j) := by
  obtain ⟨ha,ea⟩ := six_layers hl J β hi hf
  refine ⟨ha.smul_sub (hf.mono (fun k hk => Nat.le_trans hk (Nat.le_add_right _ _))) _,?_⟩
  rw [C,ip_left_sub,ip_left_smul,ea,sub_mul,one_mul]

end
end IsingStability.Stopped.Susc.Rate
