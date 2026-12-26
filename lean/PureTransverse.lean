import PhaseScale
import TorusGibbs
import TraceNormJordan
import MixingResult
import TransverseLocal

/-! ## SingleBathParity -/
/-!
# Global spin reversal at zero field

The matrix P exchanges every configuration with its negative.
The reversal acts as a fixed-point-free involution on a nonempty
torus. It commutes with every frequency-resolved X jump.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem phaseSwap_involutive (A : Type) : Function.Involutive (phaseSwap A) := by
  intro x
  funext i
  exact Bool.not_not (x i)

theorem phaseSwap_moves {A : Type} [Nonempty A] (x : Spin A) :
    phaseSwap A x ≠ x := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty A›
  have he : (!x i) = x i := congrFun h i
  cases hx : x i <;> simp [hx] at he

theorem phaseSwap_local_flip {A : Type} [DecidableEq A] (i : A) (x : Spin A) :
    phaseSwap _ (fullFlip i x) = fullFlip i (phaseSwap _ x) := by
  funext j
  by_cases h : j = i
  · subst j; simp [fullFlip,phaseSwap]
  · simp [fullFlip,phaseSwap,h]

def globalParity (d L : ℕ) : Block (Spin (TorusSite d L)) :=
  pauliX (phaseSwap _)

theorem globalParity_symmetry (d L : ℕ) :
    (globalParity d L).conjTranspose = globalParity d L ∧
      globalParity d L * globalParity d L = 1 :=
  pauliX_symmetry _ (phaseSwap_involutive _)

variable {d L : ℕ} (J β : ℝ)

theorem globalParity_commutes_X (i : TorusSite d L) :
    globalParity d L * pauliX (fullFlip i) = pauliX (fullFlip i) * globalParity d L := by
  apply Matrix.ext
  intro x y
  simp only [globalParity,pauliX,rowFlip,Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,
    zero_mul,Fintype.sum_ite_eq,phaseSwap_local_flip]

theorem globalParity_commutes_diag (a : Spin (TorusSite d L) → ℂ)
    (ha : ∀ x, a (phaseSwap _ x) = a x) :
    globalParity d L * Matrix.diagonal a = Matrix.diagonal a * globalParity d L := by
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : phaseSwap _ x = y
  · subst y; rw [ha,mul_comm]
  · simp [globalParity,pauliX,rowFlip,h]

theorem torusLoss_reversal (hl : 3 ≤ L) (i : TorusSite d L) (x : Spin (TorusSite d L)) :
    torusLoss J 0 i (phaseSwap _ x) = torusLoss J 0 i x := by
  have he := graphEnergy_swap J 0 (A := TorusSite d L) torusNbr
  rw [neg_zero] at he
  rw [torusLoss_eq_energy_diff hl,torusLoss_eq_energy_diff hl,← phaseSwap_local_flip,he,he]

theorem globalParity_commutes_jump (hl : 3 ≤ L) (i : TorusSite d L) (w : ℝ) :
    globalParity d L * (pauliX (fullFlip i) * freqProj (torusLoss J 0 i) w) =
      pauliX (fullFlip i) * freqProj (torusLoss J 0 i) w * globalParity d L := by
  rw [← Matrix.mul_assoc,globalParity_commutes_X,Matrix.mul_assoc,Matrix.mul_assoc]
  apply congrArg (fun X : Block (Spin (TorusSite d L)) => pauliX (fullFlip i) * X)
  apply globalParity_commutes_diag
  intro x
  rw [torusLoss_reversal J hl]

theorem globalParity_commutes_gibbs (d L : ℕ) :
    globalParity d L * torusGibbs d L J 0 β = torusGibbs d L J 0 β * globalParity d L := by
  apply globalParity_commutes_diag
  intro x
  have he := graphEnergy_swap J 0 torusNbr x
  rw [neg_zero] at he
  simp only [gibbsProb,he]

theorem globalParity_gibbs_trace (d : ℕ) (hl : 3 ≤ L) :
    matrixTrace _ (torusGibbs d L J 0 β * globalParity d L) = 0 := by
  let : Nonempty (TorusSite d L) := ⟨fun _ => ⟨0,by omega⟩⟩
  simp [matrixTrace_apply,torusGibbs,globalParity,pauliX,rowFlip,phaseSwap_moves]

end
end IsingStability.Stopped

/-! ## SingleBathGenerator -/
/-!
# A single transverse X bath

At zero longitudinal field, the frequency projectors and every
jump commute with P. Hence the Schrödinger generator intertwines
right multiplication by P, and P is conserved by its dual flow.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def singleBathGen (d L : ℕ) (J β : ℝ) : EndBlock (Spin (TorusSite d L)) :=
  ∑ i : TorusSite d L, ∑ w ∈ Finset.univ.image (torusLoss J 0 i),
    isingRate β w • dissipator (pauliX (fullFlip i) * freqProj (torusLoss J 0 i) w)

theorem singleBath_gkls (d L : ℕ) (J β : ℝ) : IsGKLS (singleBathGen d L J β) :=
  .sum _ _ fun _ _ => .sum _ _ fun _ _ => .scale (isingRate_pos _ _).le (.jump _)

theorem dissipator_right_symmetry {A : Type} [Fintype A] (V P M : Block A)
    (hp : P.conjTranspose = P) (hv : P * V = V * P) :
    dissipator V (M * P) = dissipator V M * P := by
  have hw := congrArg Matrix.conjTranspose hv
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp] at hw
  rw [dissipator_apply,dissipator_apply,Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul]
  simp only [Matrix.mul_assoc,← hw]
  rw [← Matrix.mul_assoc P V.conjTranspose V,← hw,Matrix.mul_assoc,hv]

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
include hl

theorem singleBath_intertwine (M : Block (Spin (TorusSite d L))) :
    singleBathGen d L J β (M * globalParity d L) = singleBathGen d L J β M * globalParity d L := by
  simp only [singleBathGen,LinearMap.sum_apply,LinearMap.smul_apply,Matrix.sum_mul,Matrix.smul_mul,
    dissipator_right_symmetry _ _ M (globalParity_symmetry d L).1
      (globalParity_commutes_jump J hl _ _)]

theorem singleBath_conserved (d : ℕ) :
    observableDual (singleBathGen d L J β) (globalParity d L) = 0 := by
  apply observableDual_unique _ (singleBath_gkls _ _ _ _)
  intro M
  rw [← singleBath_intertwine hl,(singleBath_gkls _ _ _ _).trace,Matrix.mul_zero,map_zero]

theorem singleBath_flow (d : ℕ) (t : ℝ) :
    flowDual (singleBathGen d L J β) t (globalParity d L) = globalParity d L := by
  rw [flowDual_eq_exp _ (singleBath_gkls _ _ _ _)]
  exact fixed_of_generator_zero _ _ (singleBath_conserved hl J β d) t

theorem singleBath_expectation (M : Block (Spin (TorusSite d L))) (t : ℝ) :
    matrixTrace _ (EntryFlow.flow (singleBathGen d L J β) t M * globalParity d L) =
      matrixTrace _ (M * globalParity d L) := by
  rw [trace_flow_dual_real _ (singleBath_gkls _ _ _ _),singleBath_flow hl]

end
end IsingStability.Stopped

/-! ## SingleBathGibbs -/
/-!
# Direct balance on the diagonal

The input labels with equal loss share a single X jump. A diagonal
input to the sum over frequencies satisfies the ordinary flip equation.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem projectedX_diagonal {A : Type} [Fintype A] [DecidableEq A] (f : A ≃ A)
    (hf : Function.Involutive f) (ω : A → ℝ) (a : A → ℂ) (w : ℝ) :
    dissipator (pauliX f * freqProj ω w) (Matrix.diagonal a) =
      Matrix.diagonal (fun x => (if ω (f x) = w then a (f x) else 0) -
        (if ω x = w then a x else 0)) := by
  rw [projected_jump _ _ _ (pauliX_symmetry f hf) (freqProj_projection ω w)]
  apply Matrix.ext
  intro x y
  rw [Matrix.sub_apply,pauliX,rowFlip_sandwich _ hf,one_mul,mul_one]
  by_cases h : x = y
  · subst y
    by_cases h₁ : ω (f x) = w <;> by_cases h₂ : ω x = w <;>
      simp [freqProj,Matrix.mul_diagonal,h₁,h₂,Complex.real_smul] <;> ring
  · simp [freqProj,Matrix.mul_diagonal,h,f.injective.ne h]

theorem singleX_diagonal {A : Type} [Fintype A] [DecidableEq A] (f : A ≃ A)
    (hf : Function.Involutive f) (ω : A → ℝ) (r : ℝ → ℝ) (a : A → ℂ) :
    (∑ w ∈ Finset.univ.image ω, r w • dissipator (pauliX f * freqProj ω w))
        (Matrix.diagonal a) =
      Matrix.diagonal (fun x => r (ω (f x)) • a (f x) - r (ω x) • a x) := by
  apply Matrix.ext
  intro x y
  by_cases h : x = y
  · subst y
    have hmem (i : A) := Finset.mem_image_of_mem ω (Finset.mem_univ i)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
      projectedX_diagonal f hf,Matrix.diagonal_apply_eq,smul_sub,Finset.sum_sub_distrib,
      smul_ite,smul_zero,Finset.sum_ite_eq,hmem,ite_true]
  · simp [projectedX_diagonal f hf,h,Matrix.sum_apply]

theorem singleBath_gibbs (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ) :
    singleBathGen d L J β (torusGibbs d L J 0 β) = 0 := by
  rw [singleBathGen,sum_at]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [torusGibbs,singleX_diagonal _ (fullFlip_involutive i)]
  rw [← Matrix.diagonal_zero]
  apply congrArg Matrix.diagonal
  funext x
  simp only [Complex.real_smul,← Complex.ofReal_mul]
  rw [mul_comm _ (gibbsProb J 0 β (fullFlip i x)),mul_comm _ (gibbsProb J 0 β x),
    gibbs_balance hl J 0 β i x,sub_self]

end
end IsingStability.Stopped

/-! ## SingleBathProduct -/
/-!
# The global observable as an ordered product

Every listing of the sites without repetitions gives the same matrix.
In particular no ordering convention for the product of site X's is needed.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem ordered_X_entry {A : Type} [Fintype A] [DecidableEq A] (l : List A) (hl : l.Nodup)
    (x y : Spin A) :
    (l.map fun i => pauliX (fullFlip i)).prod x y =
      if (fun j => if j ∈ l then !(x j) else x j) = y then 1 else 0 := by
  induction l generalizing x with
  | nil => simp [Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have he : (fun j => if j ∈ l then !((fullFlip i x) j) else (fullFlip i x) j) =
        (fun j => if j ∈ i :: l then !(x j) else x j) := by
      funext j
      by_cases h : j = i
      · subst j; simp [hi,fullFlip]
      · simp [h,fullFlip]
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    simp only [pauliX,rowFlip,Matrix.of_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
    exact (ih hn (fullFlip i x)).trans (by rw [he])

theorem globalParity_product {d L : ℕ} (l : List (TorusSite d L)) (hl : l.Nodup)
    (ha : ∀ j, j ∈ l) :
    (l.map fun i => pauliX (fullFlip i)).prod = globalParity d L := by
  apply Matrix.ext
  intro x y
  rw [ordered_X_entry l hl]
  simp only [ha,ite_true]
  rfl

theorem globalParity_prod_univ (d L : ℕ) :
    (Finset.univ.toList.map fun i => pauliX (fullFlip i)).prod = globalParity d L :=
  globalParity_product _ (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))

end
end IsingStability.Stopped

/-! ## SingleBathSectors -/
/-!
# Two normalized stationary states for a conserved involution

Take a density matrix M commuting with a Hermitian symmetry P. If the
expectation of P vanishes, the two restrictions M ± M P have trace one.
A generator intertwining right multiplication by P preserves stationarity.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] (M P : Block A)
    (hM : IsState M) (hp : P.conjTranspose = P) (hs : P * P = 1)
    (hc : P * M = M * P) (ht : matrixTrace _ (M * P) = 0)

include hp hs hc in
theorem sector_sandwich :
    (1 / 2 : ℝ) • ((1 + P) * M * (1 + P).conjTranspose) = M + M * P := by
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,hp,Matrix.add_mul,Matrix.one_mul,
    hc,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc M P P,hs,Matrix.mul_one,
    add_comm (M*P) M,← two_smul ℝ,smul_smul]
  norm_num

include hM hp hs hc ht in
theorem sector_plus_state : IsState (M + M * P) := by
  constructor
  · rw [← sector_sandwich M P hp hs hc]
    exact psd_smul (by norm_num) (psd_sandwich _ hM.1)
  · rw [map_add,ht,hM.2,add_zero]

include hM hp hs hc ht in
theorem sector_minus_state : IsState (M - M * P) := by
  have h := sector_plus_state M (-P) hM (by rw [Matrix.conjTranspose_neg,hp])
    (by rw [neg_mul_neg,hs]) (by rw [neg_mul,mul_neg,hc]) (by rw [mul_neg,map_neg,ht,neg_zero])
  rw [mul_neg,← sub_eq_add_neg] at h
  exact h

include hs in
theorem sector_plus_parity : (M + M * P) * P = M + M * P := by
  rw [Matrix.add_mul,Matrix.mul_assoc M P P,hs,Matrix.mul_one,add_comm]

include hs in
theorem sector_minus_parity : (M - M * P) * P = -(M - M * P) := by
  rw [Matrix.sub_mul,Matrix.mul_assoc M P P,hs,Matrix.mul_one,neg_sub]

include hc hs in
theorem sector_orthogonal : (M + M * P) * (M - M * P) = 0 := by
  have hn : P * (M - M * P) = -(M - M * P) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc P M P,hc,Matrix.mul_assoc M P P,hs,Matrix.mul_one,neg_sub]
  rw [Matrix.add_mul,Matrix.mul_assoc M P,hn,mul_neg,add_neg_cancel]

include hM hp hs hc ht in
theorem sector_distance [Nonempty A] : traceNorm ((M + M * P) - (M - M * P)) = 2 := by
  have ha := sector_plus_state M P hM hp hs hc ht
  have hb := sector_minus_state M P hM hp hs hc ht
  have hu : P ∈ unitary (Block A) := by
    change star P * P = 1 ∧ P * star P = 1
    rw [Matrix.star_eq_conjTranspose,hp]
    exact ⟨hs,hs⟩
  have hn : ‖(1 : Block A) * P‖ = ‖(1 : Block A)‖ :=
    CStarRing.norm_mul_coe_unitary _ ⟨P,hu⟩
  rw [Matrix.one_mul,norm_one] at hn
  apply le_antisymm
  · exact (traceNorm_sub_le _ _).trans (by rw [traceNorm_state _ ha,traceNorm_state _ hb];norm_num)
  · have h := traceNorm_test ((M+M*P)-(M-M*P)) P hn.le
    rw [Matrix.sub_mul,sector_plus_parity M P hs,sector_minus_parity M P hs,
      map_sub,map_neg,ha.2,hb.2,sub_neg_eq_add,one_add_one_eq_two] at h
    simpa using h

end
end IsingStability.Stopped

/-! ## SingleBathStates -/
/-!
# Remark 6.6 with explicit stationary states

At p = 1 and h = κ = 0, write M for the Gibbs state and P for global
spin reversal. The two stationary density matrices M ± MP are supported
on opposite eigenspaces. Their unhalved trace distance is exactly two.
This argument uses neither a time average nor a phase assumption.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def singleBathPlus (d L : ℕ) (J β : ℝ) : Block (Spin (TorusSite d L)) :=
  torusGibbs d L J 0 β + torusGibbs d L J 0 β * globalParity d L

def singleBathMinus (d L : ℕ) (J β : ℝ) : Block (Spin (TorusSite d L)) :=
  torusGibbs d L J 0 β - torusGibbs d L J 0 β * globalParity d L

theorem singleBath_opposite (d L : ℕ) (J β : ℝ) :
    singleBathPlus d L J β * globalParity d L = singleBathPlus d L J β ∧
    singleBathMinus d L J β * globalParity d L = -singleBathMinus d L J β ∧
    singleBathPlus d L J β * singleBathMinus d L J β = 0 :=
  let hs := (globalParity_symmetry d L).2
  ⟨sector_plus_parity _ _ hs, sector_minus_parity _ _ hs,
    sector_orthogonal _ _ hs (globalParity_commutes_gibbs J β d L)⟩

include hl

theorem singleBath_stationary_plus :
    StationaryState (singleBathGen d L J β) (singleBathPlus d L J β) := by
  obtain ⟨hp,hs⟩ := globalParity_symmetry d L
  refine (stationary_iff_generator _ _).mpr ⟨sector_plus_state _ _ (gibbs_state _ _ _ _ _) hp hs
    (globalParity_commutes_gibbs J β d L) (globalParity_gibbs_trace J β d hl),?_⟩
  rw [singleBathPlus,map_add,singleBath_intertwine hl,singleBath_gibbs d hl,Matrix.zero_mul,add_zero]

theorem singleBath_stationary_minus :
    StationaryState (singleBathGen d L J β) (singleBathMinus d L J β) := by
  obtain ⟨hp,hs⟩ := globalParity_symmetry d L
  refine (stationary_iff_generator _ _).mpr ⟨sector_minus_state _ _ (gibbs_state _ _ _ _ _) hp hs
    (globalParity_commutes_gibbs J β d L) (globalParity_gibbs_trace J β d hl),?_⟩
  rw [singleBathMinus,map_sub,singleBath_intertwine hl,singleBath_gibbs d hl,Matrix.zero_mul,sub_zero]

theorem singleBath_signs :
    matrixTrace _ (singleBathPlus d L J β * globalParity d L) = 1 ∧
    matrixTrace _ (singleBathMinus d L J β * globalParity d L) = -1 := by
  rw [(singleBath_opposite d L J β).1,(singleBath_opposite d L J β).2.1,map_neg,
    (singleBath_stationary_plus d hl J β).1.2,(singleBath_stationary_minus d hl J β).1.2]
  exact ⟨rfl,rfl⟩

theorem singleBath_distance :
    traceNorm (singleBathPlus d L J β - singleBathMinus d L J β) = 2 :=
  let h := globalParity_symmetry d L
  sector_distance _ _ (gibbs_state _ _ _ _ _) h.1 h.2
    (globalParity_commutes_gibbs J β d L) (globalParity_gibbs_trace J β d hl)

theorem singleBath_two_states :
    ∃ ρ σ, StationaryState (singleBathGen d L J β) ρ ∧
    StationaryState (singleBathGen d L J β) σ ∧ ρ ≠ σ ∧ ρ * σ = 0 ∧ traceNorm (ρ - σ) = 2 := by
  have hd := singleBath_distance d hl J β
  refine ⟨_,_,singleBath_stationary_plus d hl J β,singleBath_stationary_minus d hl J β,
    ?_,(singleBath_opposite d L J β).2.2,hd⟩
  intro he
  rw [he,sub_self,traceNorm_zero] at hd
  norm_num at hd

theorem singleBath_not_unique : ¬ ∃! ρ, StationaryState (singleBathGen d L J β) ρ := by
  rintro ⟨σ,_,hu⟩
  obtain ⟨u,v,hu',hv',hne,_⟩ := singleBath_two_states d hl J β
  exact hne ((hu u hu').trans (hu v hv').symm)

theorem singleBath_not_mixing (B c : ℝ) : ¬ ExponentialMixing (singleBathGen d L J β) B c := by
  rintro ⟨σ,hσ,hu,_⟩
  exact singleBath_not_unique d hl J β ⟨σ,hσ,hu⟩

end
end IsingStability.Stopped

/-! ## SingleBathDistance -/
/-!
# No constant replacement channel reaches distance below one

The two stationary states are at distance two. Even a target state
depending on t cannot approximate both of them at distance less than
one at that time. The replacement need not be stationary.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] (D : EndBlock A) (hD : IsGKLS D)
    (σ : Block A) (hσ : IsState σ) (t : ℝ) (ht : 0 ≤ t)
include hD hσ ht

theorem stationary_replacement_test (ρ : Block A) (hρ : StationaryState D ρ) :
    traceNorm (ρ - σ) ≤ mixingDistance (flowLinear D) (replacement σ) t := by
  apply le_csSup (s := mixingValues (flowLinear D) (replacement σ) t)
  · refine ⟨2,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    rw [replacement_state _ _ hu]
    exact state_distance_le_two _ _ (state_flow D hD t ht u hu) hσ
  · refine ⟨ρ,hρ.1,?_⟩
    change traceNorm (EntryFlow.flow D t ρ - replacement σ ρ) = _
    rw [hρ.2 t ht,replacement_state _ _ hρ.1]

theorem stationary_diameter_le (ρ τ : Block A)
    (hρ : StationaryState D ρ) (hτ : StationaryState D τ) :
    traceNorm (ρ - τ) ≤ 2 * mixingDistance (flowLinear D) (replacement σ) t := by
  rw [two_mul]
  have he : ρ - τ = (ρ - σ) - (τ - σ) := by abel
  rw [he]
  exact (traceNorm_sub_le _ _).trans (add_le_add
    (stationary_replacement_test D hD σ hσ t ht ρ hρ)
    (stationary_replacement_test D hD σ hσ t ht τ hτ))

omit hD hσ in
theorem singleBath_distance_ge_one {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
    (u : Block (Spin (TorusSite d L))) (hu : IsState u) :
    1 ≤ mixingDistance (flowLinear (singleBathGen d L J β)) (replacement u) t := by
  have h := stationary_diameter_le _ (singleBath_gkls d L J β) u hu t ht _ _
    (singleBath_stationary_plus d hl J β) (singleBath_stationary_minus d hl J β)
  rw [singleBath_distance d hl] at h
  linarith only [h]

omit hD hσ in
theorem singleBath_no_half {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ) :
    ¬ ∃ u : Block (Spin (TorusSite d L)), IsState u ∧
      mixingDistance (flowLinear (singleBathGen d L J β)) (replacement u) t ≤ 1/2 := by
  rintro ⟨u,hu,h⟩
  linarith only [singleBath_distance_ge_one t ht hl J β u hu,h]

end
end IsingStability.Stopped

/-! ## SingleYBathParity -/
/-!
# Pure Y coupling and the phases in the global symmetry

The row amplitude of the global spin reversal is a product of imaginary
phases. This choice gives a Hermitian involution for both even and odd
numbers of sites.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def spinYPhase (b : Bool) : ℂ := if b then -Complex.I else Complex.I

theorem spinYPhase_not (b : Bool) : spinYPhase (!b) = -spinYPhase b := by
  cases b <;> simp [spinYPhase]

theorem spinYPhase_conj (b : Bool) : star (spinYPhase (!b)) = spinYPhase b := by
  cases b <;> simp [spinYPhase,Complex.conj_I]

theorem spinYPhase_mul (b : Bool) : spinYPhase b * spinYPhase (!b) = 1 := by
  cases b <;> simp [spinYPhase,Complex.I_mul_I]

def totalYPhase {A : Type} [Fintype A] (x : Spin A) : ℂ := ∏ i, spinYPhase (x i)

theorem totalYPhase_flip {A : Type} [Fintype A] [DecidableEq A] (i : A) (x : Spin A) :
    totalYPhase (fullFlip i x) = -totalYPhase x := by
  unfold totalYPhase
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j : A => spinYPhase (x j)) (Finset.mem_univ i)]
  have hf : fullFlip i x i = !(x i) := Function.update_self _ _ _
  rw [hf,spinYPhase_not,neg_mul]
  have he : ∏ j ∈ Finset.univ.erase i, spinYPhase ((fullFlip i x) j) =
      ∏ j ∈ Finset.univ.erase i, spinYPhase (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [fullFlip,(Finset.mem_erase.mp hj).1]
  rw [he]

def globalYParity (d L : ℕ) : Block (Spin (TorusSite d L)) :=
  rowFlip (phaseSwap _) totalYPhase

theorem globalYParity_symmetry (d L : ℕ) :
    (globalYParity d L).conjTranspose = globalYParity d L ∧
      globalYParity d L * globalYParity d L = 1 := by
  apply rowFlip_symmetry _ (phaseSwap_involutive _) totalYPhase
  · intro x
    simp only [totalYPhase,star_prod,phaseSwap,Equiv.coe_fn_mk,spinYPhase_conj]
  · intro x
    simp only [totalYPhase,← Finset.prod_mul_distrib,phaseSwap,Equiv.coe_fn_mk,
      spinYPhase_mul,Finset.prod_const_one]

variable {d L : ℕ} (J β : ℝ)

theorem globalYParity_commutes_Y (i : TorusSite d L) :
    globalYParity d L * pauliY (fullFlip i) (fun x => x i) =
      pauliY (fullFlip i) (fun x => x i) * globalYParity d L := by
  apply Matrix.ext
  intro x y
  simp only [globalYParity,pauliY,rowFlip,Matrix.mul_apply,Matrix.of_apply,ite_mul,
    zero_mul,Fintype.sum_ite_eq,phaseSwap_local_flip,totalYPhase_flip]
  have hn : (if phaseSwap _ x i then -Complex.I else Complex.I) =
      -(if x i then -Complex.I else Complex.I) := spinYPhase_not _
  rw [hn]
  split_ifs <;> ring

theorem globalYParity_commutes_diag (a : Spin (TorusSite d L) → ℂ)
    (ha : ∀ x, a (phaseSwap _ x) = a x) :
    globalYParity d L * Matrix.diagonal a = Matrix.diagonal a * globalYParity d L := by
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : phaseSwap _ x = y
  · subst y; rw [ha,mul_comm]
  · simp [globalYParity,rowFlip,h]

theorem globalYParity_commutes_jump (hl : 3 ≤ L) (i : TorusSite d L) (w : ℝ) :
    globalYParity d L * (pauliY (fullFlip i) (fun x => x i) * freqProj (torusLoss J 0 i) w) =
      pauliY (fullFlip i) (fun x => x i) * freqProj (torusLoss J 0 i) w * globalYParity d L := by
  rw [← Matrix.mul_assoc,globalYParity_commutes_Y,Matrix.mul_assoc,Matrix.mul_assoc]
  apply congrArg (fun X : Block (Spin (TorusSite d L)) =>
    pauliY (fullFlip i) (fun x => x i) * X)
  apply globalYParity_commutes_diag
  intro x
  rw [torusLoss_reversal J hl]

theorem globalYParity_commutes_gibbs (d L : ℕ) :
    globalYParity d L * torusGibbs d L J 0 β = torusGibbs d L J 0 β * globalYParity d L := by
  apply globalYParity_commutes_diag
  intro x
  have he := graphEnergy_swap J 0 torusNbr x
  rw [neg_zero] at he
  simp only [gibbsProb,he]

theorem globalYParity_gibbs_trace (d : ℕ) (hl : 3 ≤ L) :
    matrixTrace _ (torusGibbs d L J 0 β * globalYParity d L) = 0 := by
  let : Nonempty (TorusSite d L) := ⟨fun _ => ⟨0,by omega⟩⟩
  simp [matrixTrace_apply,torusGibbs,globalYParity,rowFlip,phaseSwap_moves]

end
end IsingStability.Stopped

/-! ## SingleYBathGenerator -/
/-!
# A single transverse Y bath

At zero longitudinal field, the frequency projectors and every
jump commute with P. Hence the Schrödinger generator intertwines
right multiplication by P, and P is conserved by its dual flow.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def singleYBathGen (d L : ℕ) (J β : ℝ) : EndBlock (Spin (TorusSite d L)) :=
  ∑ i : TorusSite d L, ∑ w ∈ Finset.univ.image (torusLoss J 0 i),
    isingRate β w • dissipator (pauliY (fullFlip i) (fun x => x i) * freqProj (torusLoss J 0 i) w)

theorem singleYBath_gkls (d L : ℕ) (J β : ℝ) : IsGKLS (singleYBathGen d L J β) :=
  .sum _ _ fun _ _ => .sum _ _ fun _ _ => .scale (isingRate_pos _ _).le (.jump _)

variable {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
include hl

theorem singleYBath_intertwine (M : Block (Spin (TorusSite d L))) :
    singleYBathGen d L J β (M * globalYParity d L) = singleYBathGen d L J β M * globalYParity d L := by
  simp only [singleYBathGen,LinearMap.sum_apply,LinearMap.smul_apply,Matrix.sum_mul,Matrix.smul_mul,
    dissipator_right_symmetry _ _ M (globalYParity_symmetry d L).1
      (globalYParity_commutes_jump J hl _ _)]

theorem singleYBath_conserved (d : ℕ) :
    observableDual (singleYBathGen d L J β) (globalYParity d L) = 0 := by
  apply observableDual_unique _ (singleYBath_gkls _ _ _ _)
  intro M
  rw [← singleYBath_intertwine hl,(singleYBath_gkls _ _ _ _).trace,Matrix.mul_zero,map_zero]

theorem singleYBath_flow (d : ℕ) (t : ℝ) :
    flowDual (singleYBathGen d L J β) t (globalYParity d L) = globalYParity d L := by
  rw [flowDual_eq_exp _ (singleYBath_gkls _ _ _ _)]
  exact fixed_of_generator_zero _ _ (singleYBath_conserved hl J β d) t

theorem singleYBath_expectation (M : Block (Spin (TorusSite d L))) (t : ℝ) :
    matrixTrace _ (EntryFlow.flow (singleYBathGen d L J β) t M * globalYParity d L) =
      matrixTrace _ (M * globalYParity d L) := by
  rw [trace_flow_dual_real _ (singleYBath_gkls _ _ _ _),singleYBath_flow hl]

end
end IsingStability.Stopped

/-! ## SingleYBathGibbs -/
/-!
# Identical diagonal action of the two pure baths

The local phases cancel on a diagonal input, frequency by frequency.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem projectedY_eq_X_diagonal {A : Type} [Fintype A] [DecidableEq A]
    (f : A ≃ A) (b : A → Bool) (hf : Function.Involutive f) (hb : ∀ x, b (f x) = !b x)
    (ω : A → ℝ) (a : A → ℂ) (w : ℝ) :
    dissipator (pauliY f b * freqProj ω w) (Matrix.diagonal a) =
      dissipator (pauliX f * freqProj ω w) (Matrix.diagonal a) := by
  rw [projected_jump _ _ _ (pauliY_symmetry f b hf hb) (freqProj_projection ω w),
    projected_jump _ _ _ (pauliX_symmetry f hf) (freqProj_projection ω w)]
  apply congrArg (fun U : Block A => U - _)
  apply Matrix.ext
  intro x y
  rw [pauliY,pauliX,rowFlip_sandwich _ hf,rowFlip_sandwich _ hf,one_mul,mul_one]
  by_cases h : x = y
  · subst y
    rw [mul_right_comm,hb,show (if b x then -Complex.I else Complex.I) *
      (if !b x then -Complex.I else Complex.I) = 1 from spinYPhase_mul _,one_mul]
  · simp [freqProj,Matrix.mul_diagonal,f.injective.ne h]

theorem singleYBath_diagonal (d L : ℕ) (J β : ℝ) (a : Spin (TorusSite d L) → ℂ) :
    singleYBathGen d L J β (Matrix.diagonal a) = singleBathGen d L J β (Matrix.diagonal a) := by
  rw [singleYBathGen,singleBathGen,sum_at,sum_at]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_at,sum_at]
  apply Finset.sum_congr rfl
  intro w _
  rw [LinearMap.smul_apply,LinearMap.smul_apply,
    projectedY_eq_X_diagonal _ _ (fullFlip_involutive i) (fun x => Function.update_self _ _ _)]

theorem singleYBath_gibbs (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ) :
    singleYBathGen d L J β (torusGibbs d L J 0 β) = 0 :=
  (singleYBath_diagonal d L J β _).trans (singleBath_gibbs d hl J β)

end
end IsingStability.Stopped

/-! ## SingleYBathProduct -/
/-! # The Y symmetry as a product in any order -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem ordered_Y_entry {A : Type} [Fintype A] [DecidableEq A] (l : List A) (hl : l.Nodup)
    (x y : Spin A) :
    (l.map fun i => pauliY (fullFlip i) (fun z => z i)).prod x y =
      (∏ j ∈ l.toFinset, spinYPhase (x j)) * (l.map fun i => pauliX (fullFlip i)).prod x y := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hn' : i ∉ l.toFinset := fun h => hi (List.mem_toFinset.mp h)
    have he : (∏ j ∈ l.toFinset, spinYPhase (fullFlip i x j)) =
        ∏ j ∈ l.toFinset, spinYPhase (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j ≠ i := fun h => hn' (h ▸ hj)
      simp [fullFlip,hj']
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply,List.map_cons,List.prod_cons,Matrix.mul_apply,
      List.toFinset_cons,Finset.prod_insert hn']
    simp only [pauliY,pauliX,rowFlip,Matrix.of_apply,ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq]
    have t := ih hn (fullFlip i x)
    rw [he] at t
    simp only [pauliY,pauliX,rowFlip] at t
    rw [t,mul_assoc]
    simp only [spinYPhase,ite_mul]

theorem globalYParity_product {d L : ℕ} (l : List (TorusSite d L)) (hl : l.Nodup)
    (ha : ∀ j, j ∈ l) :
    (l.map fun i => pauliY (fullFlip i) (fun z => z i)).prod = globalYParity d L := by
  apply Matrix.ext
  intro x y
  have h : l.toFinset = Finset.univ := by ext i; simp [ha]
  rw [ordered_Y_entry l hl,globalParity_product l hl ha,h]
  simp [globalYParity,globalParity,pauliX,rowFlip,totalYPhase]

theorem globalYParity_prod_univ (d L : ℕ) :
    (Finset.univ.toList.map fun i => pauliY (fullFlip i) (fun z => z i)).prod = globalYParity d L :=
  globalYParity_product _ (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))

end
end IsingStability.Stopped

/-! ## SingleYBathStates -/
/-!
# The Y counterpart of Remark 6.6 with explicit stationary states

At p = 0 and h = κ = 0, write M for the Gibbs state and P for the product of
site Y matrices. The two stationary density matrices M ± MP are supported
on opposite eigenspaces. Their unhalved trace distance is exactly two.
This argument uses neither a time average nor a phase assumption.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ)

def singleYBathPlus (d L : ℕ) (J β : ℝ) : Block (Spin (TorusSite d L)) :=
  torusGibbs d L J 0 β + torusGibbs d L J 0 β * globalYParity d L

def singleYBathMinus (d L : ℕ) (J β : ℝ) : Block (Spin (TorusSite d L)) :=
  torusGibbs d L J 0 β - torusGibbs d L J 0 β * globalYParity d L

theorem singleYBath_opposite (d L : ℕ) (J β : ℝ) :
    singleYBathPlus d L J β * globalYParity d L = singleYBathPlus d L J β ∧
    singleYBathMinus d L J β * globalYParity d L = -singleYBathMinus d L J β ∧
    singleYBathPlus d L J β * singleYBathMinus d L J β = 0 :=
  let hs := (globalYParity_symmetry d L).2
  ⟨sector_plus_parity _ _ hs, sector_minus_parity _ _ hs,
    sector_orthogonal _ _ hs (globalYParity_commutes_gibbs J β d L)⟩

include hl

theorem singleYBath_stationary_plus :
    StationaryState (singleYBathGen d L J β) (singleYBathPlus d L J β) := by
  obtain ⟨hp,hs⟩ := globalYParity_symmetry d L
  refine (stationary_iff_generator _ _).mpr ⟨sector_plus_state _ _ (gibbs_state _ _ _ _ _) hp hs
    (globalYParity_commutes_gibbs J β d L) (globalYParity_gibbs_trace J β d hl),?_⟩
  rw [singleYBathPlus,map_add,singleYBath_intertwine hl,singleYBath_gibbs d hl,Matrix.zero_mul,add_zero]

theorem singleYBath_stationary_minus :
    StationaryState (singleYBathGen d L J β) (singleYBathMinus d L J β) := by
  obtain ⟨hp,hs⟩ := globalYParity_symmetry d L
  refine (stationary_iff_generator _ _).mpr ⟨sector_minus_state _ _ (gibbs_state _ _ _ _ _) hp hs
    (globalYParity_commutes_gibbs J β d L) (globalYParity_gibbs_trace J β d hl),?_⟩
  rw [singleYBathMinus,map_sub,singleYBath_intertwine hl,singleYBath_gibbs d hl,Matrix.zero_mul,sub_zero]

theorem singleYBath_signs :
    matrixTrace _ (singleYBathPlus d L J β * globalYParity d L) = 1 ∧
    matrixTrace _ (singleYBathMinus d L J β * globalYParity d L) = -1 := by
  rw [(singleYBath_opposite d L J β).1,(singleYBath_opposite d L J β).2.1,map_neg,
    (singleYBath_stationary_plus d hl J β).1.2,(singleYBath_stationary_minus d hl J β).1.2]
  exact ⟨rfl,rfl⟩

theorem singleYBath_distance :
    traceNorm (singleYBathPlus d L J β - singleYBathMinus d L J β) = 2 :=
  let h := globalYParity_symmetry d L
  sector_distance _ _ (gibbs_state _ _ _ _ _) h.1 h.2
    (globalYParity_commutes_gibbs J β d L) (globalYParity_gibbs_trace J β d hl)

theorem singleYBath_two_states :
    ∃ ρ σ, StationaryState (singleYBathGen d L J β) ρ ∧
    StationaryState (singleYBathGen d L J β) σ ∧ ρ ≠ σ ∧ ρ * σ = 0 ∧ traceNorm (ρ - σ) = 2 := by
  have hd := singleYBath_distance d hl J β
  refine ⟨_,_,singleYBath_stationary_plus d hl J β,singleYBath_stationary_minus d hl J β,
    ?_,(singleYBath_opposite d L J β).2.2,hd⟩
  intro he
  rw [he,sub_self,traceNorm_zero] at hd
  norm_num at hd

theorem singleYBath_not_unique : ¬ ∃! ρ, StationaryState (singleYBathGen d L J β) ρ := by
  rintro ⟨σ,_,hu⟩
  obtain ⟨u,v,hu',hv',hne,_⟩ := singleYBath_two_states d hl J β
  exact hne ((hu u hu').trans (hu v hv').symm)

theorem singleYBath_not_mixing (B c : ℝ) : ¬ ExponentialMixing (singleYBathGen d L J β) B c := by
  rintro ⟨σ,hσ,hu,_⟩
  exact singleYBath_not_unique d hl J β ⟨σ,hσ,hu⟩

end
end IsingStability.Stopped

/-! ## SingleYBathDistance -/
/-! # Pure Y bath with arbitrary replacement states -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable (t : ℝ) (ht : 0 ≤ t)
include ht

theorem singleYBath_distance_ge_one {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ)
    (u : Block (Spin (TorusSite d L))) (hu : IsState u) :
    1 ≤ mixingDistance (flowLinear (singleYBathGen d L J β)) (replacement u) t := by
  have h := stationary_diameter_le _ (singleYBath_gkls d L J β) u hu t ht _ _
    (singleYBath_stationary_plus d hl J β) (singleYBath_stationary_minus d hl J β)
  rw [singleYBath_distance d hl] at h
  linarith only [h]

theorem singleYBath_no_half {d L : ℕ} (hl : 3 ≤ L) (J β : ℝ) :
    ¬ ∃ u : Block (Spin (TorusSite d L)), IsState u ∧
      mixingDistance (flowLinear (singleYBathGen d L J β)) (replacement u) t ≤ 1/2 := by
  rintro ⟨u,hu,h⟩
  linarith only [singleYBath_distance_ge_one t ht hl J β u hu,h]

end
end IsingStability.Stopped

/-! ## BathEndpoints -/
/-!
# Pure transverse baths inside the weighted family

The two endpoints have different conserved observables. Both conclusions
hold for all real couplings and temperatures at zero field and dephasing.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀]

theorem referenceGen_at_one (d L : ℕ) (J β : ℝ) (hp : bath.p = 1) :
    referenceGen d L J 0 β 0 = singleBathGen d L J β := by
  unfold referenceGen singleBathGen
  apply Finset.sum_congr rfl
  intro i _
  rw [torusSiteGen,siteOp_jumps _ _ _ _ _ (fullFlip_involutive i)
    (fun x => Function.update_self _ _ _),hp,one_smul,sub_self,zero_smul,zero_smul,add_zero,add_zero]
  rfl

theorem referenceGen_at_zero (d L : ℕ) (J β : ℝ) (hp : bath.p = 0) :
    referenceGen d L J 0 β 0 = singleYBathGen d L J β := by
  unfold referenceGen singleYBathGen
  apply Finset.sum_congr rfl
  intro i _
  rw [torusSiteGen,siteOp_jumps _ _ _ _ _ (fullFlip_involutive i)
    (fun x => Function.update_self _ _ _),hp,zero_smul,sub_zero,one_smul,zero_smul,zero_add,add_zero]
  rfl

variable (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β : ℝ) (hp : bath.p = 0 ∨ bath.p = 1)
include hl hp

theorem endpoint_conserved :
    observableDual (referenceGen d L J 0 β 0)
      (if bath.p = 0 then globalYParity d L else globalParity d L) = 0 := by
  rcases hp with h|h
  · rw [referenceGen_at_zero _ _ _ _ h,ite_eq_left h,singleYBath_conserved hl]
  · rw [referenceGen_at_one _ _ _ _ h,ite_eq_right (show bath.p ≠ 0 by rw [h];norm_num),
      singleBath_conserved hl]

theorem endpoint_two_states :
    ∃ ρ σ, StationaryState (referenceGen d L J 0 β 0) ρ ∧
    StationaryState (referenceGen d L J 0 β 0) σ ∧ ρ ≠ σ ∧ ρ * σ = 0 ∧ traceNorm (ρ - σ) = 2 := by
  rcases hp with h|h
  · rw [referenceGen_at_zero _ _ _ _ h]
    exact singleYBath_two_states d hl J β
  · rw [referenceGen_at_one _ _ _ _ h]
    exact singleBath_two_states d hl J β

theorem endpoint_not_unique :
    ¬ ∃! ρ, StationaryState (referenceGen d L J 0 β 0) ρ := by
  rintro ⟨σ,_,hu⟩
  obtain ⟨u,v,hu',hv',hne,_⟩ := endpoint_two_states d hl J β hp
  exact hne ((hu u hu').trans (hu v hv').symm)

theorem endpoint_not_mixing (B c : ℝ) :
    ¬ ExponentialMixing (referenceGen d L J 0 β 0) B c := by
  rintro ⟨σ,hσ,hu,_⟩
  exact endpoint_not_unique d hl J β hp ⟨σ,hσ,hu⟩

theorem endpoint_distance_ge_one (t : ℝ) (ht : 0 ≤ t)
    (u : Block (Spin (TorusSite d L))) (hu : IsState u) :
    1 ≤ mixingDistance (flowLinear (referenceGen d L J 0 β 0)) (replacement u) t := by
  rcases hp with h|h
  · rw [referenceGen_at_zero _ _ _ _ h]
    exact singleYBath_distance_ge_one t ht hl J β u hu
  · rw [referenceGen_at_one _ _ _ _ h]
    exact singleBath_distance_ge_one t ht hl J β u hu

end
end IsingStability.Stopped.Weighted

/-! ## BathSharp -/
/-! # Necessity and sufficiency of positive damping at zero field -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀]

theorem damping_criterion (d : ℕ) (J h β κ : ℝ) (hk : 0 ≤ κ) :
    0 < dephasingRate d J h β κ ↔ 0 < κ ∨ (0 < bath.p ∧ bath.p < 1) := by
  rw [← damped_iff d J h β κ hk]
  have hw : 0 < weight ↔ 0 < bath.p ∧ bath.p < 1 := by
    rw [weight, mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2), lt_min_iff, sub_pos]
  rw [← hw]
  exact ⟨fun hd => hd.enabled, fun h' => ⟨h'⟩⟩

theorem zero_field_unique_iff (d : ℕ) {L : ℕ} (hl : 3 ≤ L) (J β κ : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) :
    (∃! ρ, StationaryState (referenceGen d L J 0 β κ) ρ) ↔
    0 < dephasingRate d J 0 β κ := by
  constructor
  · intro hu
    rw [damping_criterion d J 0 β κ hk]
    by_contra hf
    have hκ := le_antisymm (le_of_not_gt (fun h => hf (.inl h))) hk
    have hp : bath.p = 0 ∨ bath.p = 1 := by
      rcases bath.lo.eq_or_lt with h|h
      · exact .inl h.symm
      exact .inr (le_antisymm bath.hi (le_of_not_gt (fun h' => hf (.inr ⟨h,h'⟩))))
    subst κ
    exact endpoint_not_unique d hl J β hp hu
  · intro hα
    have := (damped_iff d J 0 β κ hk).mpr hα
    have hm := gibbs_convergence (d := d) hl J 0 β κ hJ hβ hk
    exact ⟨_,hm.1,hm.2.1⟩

end
end IsingStability.Stopped.Weighted
