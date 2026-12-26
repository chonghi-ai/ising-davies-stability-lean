import Lemma44
open IsingStability.Stopped
set_option autoImplicit false
set_option pp.proofs false
#check coupled_marginal_identities
#check coupled_marginal_identities_of_flow
#check exit_flux
#check stopped_generator_identities
#check killed_trace_loss
#print InteriorSplit
#print psd

example : psd (1 : Matrix Unit Unit ℂ) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [Complex.star_def, Complex.normSq_apply] using Complex.normSq_nonneg (v ())
example : ¬ psd (Matrix.of (fun (_ _ : Unit) => Complex.I)) := by
  intro h
  have q := psd_diag_im h ()
  simp at q
example : psd ((7:ℝ) • (1 : Matrix Unit Unit ℂ)) := by
  apply psd_smul (by norm_num)
  refine ⟨by simp, fun v => ?_⟩
  simpa [Complex.star_def, Complex.normSq_apply] using Complex.normSq_nonneg (v ())

example (u : Bool × Bool) :
    liftCore (Bool × Bool) (flipShared ℝ)
      (fun j => if j = (u, false) then (1 : ℝ) else 0) (u, true) = 1 := by
  rw [flipShared_on_atom]
  simp
example (x : ((Bool × Bool) × Bool) → ℝ) :
    ∑ i, liftCore (Bool × Bool) (flipShared ℝ) x i = 0 :=
  liftCore_total (flipShared ℝ) LinearMap.id (flipShared_total _) x

example (c d : Spin (Fin 3)) (s : Spin (Fin 2)) :
    (writeSpin (.inr 1) (c, s) true).2 ≠ (writeSpin (.inr 1) (d, s) false).2 :=
  (writeSpin_exit_iff (.inr 1) c d s _ _).mpr ⟨rfl, by decide⟩
example (c d : Spin (Fin 3)) (s : Spin (Fin 2)) :
    (writeSpin (.inl 1) (c, s) true).2 = (writeSpin (.inl 1) (d, s) false).2 :=
  writeSpin_core _ _ _ _ _ _
example :
    Fintype.card {p : Spin (Sum (Fin 3) (Fin 2)) × Spin (Sum (Fin 3) (Fin 2)) //
      ∀ s, p.1 (.inr s) = p.2 (.inr s)} = 256 := by
  rw [goodLabels_card]
  simp

/-- One shared site, opposite endpoint thresholds. Every carried entry exits,
even when the common generator redistributes blocks arbitrarily. -/
example {W : Type} [Fintype W] (M : Block W)
    (D : (Spin Unit → Block W) →ₗ[ℝ] (Spin Unit → Block W)) :
    let p : Unit → Spin Unit × Spin Unit → ℝ := fun _ x => if x.1 () then 1 else 0
    let g : Good (Spin Unit) (Spin Unit) := ((fun _ => true, fun _ => false), fun _ => false)
    (∑ e, exitMap p (fun _ => writeSpin (.inr ())) D (atom g M) e) = M := by
  dsimp only
  rw [exit_flux (fun _ : Unit => Sum.inr ())]
  simp [atom_apply, smul_ite]

/-- The kernel annihilates the zero input, even for non-trivial updates. -/
example {C S I W : Type} [Fintype C] [Fintype S] [Fintype I] [Fintype W]
    (p : I → C × S → ℝ) (put : I → C × S → Bool → C × S)
    (D : (S → Block W) →ₗ[ℝ] (S → Block W)) :
    exitMap p put D 0 = 0 := map_zero _
