import ProjectClockJoint
import WindowCounterReset

/-!
# Positive atoms in the projected law have real-mark witnesses

A lift provides a legal local history. Its mark bins for the retained
rings have positive lengths by the projected Poisson marginal.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Finset ℝ) (e : A ↪ B) (p : A → Spin A → ℝ) (q : B → Spin B → ℝ)
    (dA : A → ℕ) (dB : B → ℕ) (k l : ℕ) (Q : ClockJoint B s)

theorem clockJoint_cell (P : ClockJoint A s)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (hP : ∀ n u m U, 0 ≤ P n u m U)
    (hm : ClockMarginals s t P) {n : ℕ} {u : Fin n → A} {m : Fin n → ↥s}
    {U : Bool → Spin A} (hU : 0 < P n u m U) (j : Fin n) :
    (m j).val ∈ clockCell s (m j) := by
  have hn : 0 < ∑ V, P n u m V :=
    lt_of_lt_of_le hU (Finset.single_le_sum (f := P n u m) (fun _ _ => hP _ _ _ _) (Finset.mem_univ _))
  rw [(clockMarginals_iff s P t).mp hm] at hn
  have hpos := Midpoint.mass_nonneg s (hs _ (m j).property).1
  have hne : Midpoint.mass s (m j).val ≠ 0 := by
    intro h0
    exact (right_ne_zero_of_mul (ne_of_gt hn)) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  exact ⟨sub_pos.mp (lt_of_le_of_ne hpos hne.symm),le_rfl⟩

omit [Fintype B] in
theorem projectJoint_support (hd : ∀ x, dA x < k → dB (e x) < l)
    (hp : ∀ x, dA x < k → ∀ σ, p x (σ ∘ e) = q (e x) σ)
    (hp' : ∀ i σ, p i σ ∈ s) (hq' : ∀ i σ, q i σ ∈ s)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) {t : ℝ}
    (hQ : ∀ n u m U, 0 ≤ Q n u m U) (hl : ClockSupport s q dB l Q)
    (hm : ClockMarginals s t (projectJoint s e Q)) :
    ClockSupport s p dA k (projectJoint s e Q) := by
  have hloc (z : ClockAtom A s) (hz : 0 < clockJointMass s (projectJoint s e Q) z) :
      localHistory s p dA k (clockEncode s z.1.2) z.2 := by
    obtain ⟨⟨⟨n,u,m⟩,U⟩,rfl,hU⟩ :=
      pushMass_pos (clipAtom s e) (clockJointMass s Q) z hz
    obtain ⟨v,hv,hu⟩ := hl n u m U hU
    exact clockClip_history s e p q dA dB k l hd hp ⟨n,u,m⟩ U
      ((rawHistory_iff_local s q dB l hq' u v m hv U).mp hu)
  intro n u m U hU
  have hv := clockJoint_cell s _ hs (projectJoint_nonneg s e Q hQ) hm hU
  exact ⟨_,hv,(rawHistory_iff_local s p dA k hp' u _ m hv U).mpr (hloc ⟨⟨n,u,m⟩,U⟩ hU)⟩

theorem projectJoint_witness (hd : ∀ x, dA x < k → dB (e x) < l)
    (hp : ∀ x, dA x < k → ∀ σ, p x (σ ∘ e) = q (e x) σ)
    (hp' : ∀ i σ, p i σ ∈ s) (hq' : ∀ i σ, q i σ ∈ s)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (x : A) {t y : ℝ} (hw : WindowWitness s q dB l (e x) t y Q) :
    WindowWitness s p dA k x t y (projectJoint s e Q) := by
  have : Nonempty B := ⟨e x⟩
  obtain ⟨hQ,hm,hl,he⟩ := hw
  have hm' := projectJoint_marginals s e Q hs h1 hQ hm
  exact ⟨projectJoint_nonneg s e Q hQ,hm',
    projectJoint_support s e p q dA dB k l Q hd hp hp' hq' hs hQ hl hm',
    projectJoint_moment s e Q (clockJointMass_summable s Q hs h1 hQ hm) x hQ he⟩

end
end IsingStability.Stopped

