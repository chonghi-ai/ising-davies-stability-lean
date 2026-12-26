import OrderedPrefix
import TorusSpeedMass

open IsingStability.Stopped
set_option autoImplicit false
set_option pp.proofs false

#print FiniteSpeed
#print SpeedMassBounds
#print speedTerm
#print speedTheta
#print speedBin
#print routeCount
#print scanEdge
#print scanOrder
#print OrderedPrefix
#print farFrom
#print wordEvent
#print survivalMu
#print integratedExit
#print halfLayer
#check farFrom_iff
#check scanFar_step
#check scanFar_orderedPrefix
#check scanFar_le_length
#check wordEvent_peel
#check scanFar_recurrence
#check scanFar_backward_one
#check scanFar_binomial
#check scanFar_impossible
#check speedBin_le_term
#check speedBin_back_le
#check speedTerm_lt_theta
#check speedTheta_le_exp_mul
#check torusSpeedGeometry_layer
#check finite_speed_ordered_paths
#check torus_finite_speed_ordered_paths
#check pathRun_exit_limit
#check infection_limsup_le
#check infection_layer_limsup_le
#check cone_layer_eventually_le
#check speed_mass_bounds
#check torus_speed_mass_bounds

section Witness
variable {C S E V : Type} {D n ℓ : ℕ} {g : ShellGraph C S E}
    (G : SpeedGeometry g D) (ψ : C ⊕ S ↪ V) (s : Finset ℝ) (x : C ⊕ S)

example (a : Fin n → Toss V s) (rev : Bool) (hlt : n < ℓ) :
    ¬ scanFar G ψ s rev x ℓ a :=
  fun h => hlt.not_ge (scanFar_le_length G ψ s rev x ℓ a h)

example (a : Fin 0 → Toss V s) (rev : Bool) : scanFar G ψ s rev x 0 a :=
  scanFar_zero G ψ s rev x a

example (a : Fin n → Toss V s)
    (h : farFrom G.dist x ℓ (backCone g ψ s a {x})) :
    ∃ τ : Fin ℓ → Fin n, StrictAnti τ := by
  obtain ⟨_,τ,_,ht,_⟩ := scanFar_orderedPrefix G ψ s true x ℓ a h
  exact ⟨τ,ht⟩

example (a : Fin n → Toss V s)
    (h : farFrom G.dist x ℓ (infection g ψ s a {x})) :
    ∃ τ : Fin ℓ → Fin n, StrictMono τ := by
  obtain ⟨_,τ,_,ht,_⟩ := scanFar_orderedPrefix G ψ s false x ℓ a h
  exact ⟨τ,ht⟩

end Witness

example (d n ℓ : ℕ) (T : ℝ) (hT : 0 < T) (hd : 0 < d) (rev : Bool) :
    speedBin (2*d) rev n ℓ (T/n) < speedTheta d ℓ T :=
  (speedBin_le_term _ _ _ _ _ hT.le hd).trans_lt (speedTerm_lt_theta _ _ _ hd hT)

example (d n ℓ : ℕ) (δ : ℝ) : speedBin (2*d) true n (ℓ+1) δ * (2*d : ℝ) =
    speedBin (2*d) false n (ℓ+1) δ := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using speedBin_back_mul (2*d) n ℓ δ

example (D n : ℕ) (δ : ℝ) : speedBin D true n 1 δ = n * δ := by
  simp [speedBin, routeCount]

example (D : ℕ) (rev : Bool) : speedBin D rev 0 0 0 = 1 := speedBin_zero _ _ _ _

example (D : ℕ) (rev : Bool) (δ : ℝ) : speedBin D rev 2 3 δ = 0 :=
  speedBin_eq_zero_of_lt D rev 2 3 δ (by decide)

example (d : ℕ) : speedTheta d 0 0 = 1 := by simp [speedTheta_zero]
example : speedTerm 1 3 (3/16) = 9/1024 := by norm_num [speedTerm, Nat.factorial]
example : speedBin 2 false 3 3 (1/16) = 1/512 := by norm_num [speedBin, routeCount]
example : speedBin 2 true 3 3 (1/16) = 1/1024 := by norm_num [speedBin, routeCount]
example : speedBin 4 false 2 2 (1/121) = 16/14641 := by norm_num [speedBin, routeCount]
example : speedBin 4 true 2 2 (1/121) = 4/14641 := by norm_num [speedBin, routeCount]
example : halfLayer 4 = 1 ∧ halfLayer 5 = 2 ∧ halfLayer 6 = 2 := by decide

section Torus
variable (j : TorusSite 2 13) (J h β : ℝ)
#check torus_finite_speed_ordered_paths (b := 11) (by decide : 0 < 2) j 4
  (by decide) (by decide) (by decide) J h β (2/121) (by norm_num) 2 (by norm_num)

example :
    let G := torusSpeedGeometry (by decide : 3 ≤ 13) j 4
    let ψ := comparisonBallEmbedding j 4 (by decide : 2*4+3 ≤ 11)
    let s := heatThresholds (torusProb (d := 2) (b := 11) J h β)
    let c := centerCore j 4 (by decide)
    wordEvent (tossMass (TorusSite 2 11) s (1/121)) 2
      (fun a => farFrom G.dist (.inl c) 2 (backCone (torusShell 2 13 (by decide) j 4) ψ s a {.inl c})) ≤ 4/14641 := by
  let hf := torus_finite_speed_ordered_paths (b := 11) (by decide : 0 < 2) j 4
    (by decide) (by decide) (by decide) J h β (2/121) (by norm_num) 2 (by norm_num)
  have he := hf.binomial true (.inl (centerCore j 4 (by decide))) 2
  rw [show (2/121:ℝ) / (↑(2:ℕ):ℝ) = 1/121 by norm_num,
    show speedBin (2*2) true 2 2 (1/121) = 4/14641 by norm_num [speedBin, routeCount]] at he
  exact he

end Torus

section Cut
variable (j : TorusSite 1 11)
  (η : Label (CoreAt (torusDepth j) 4) (LayersAt (torusDepth j) 4))
  (ρ : Block (Spin (ExteriorAt (torusDepth j) 4))) (hρ : psd ρ) (ht : matrixTrace _ ρ = 1)
#check torus_speed_mass_bounds (b := 13) (by decide : 0 < 1) j 4 (by decide)
  (by decide) (by decide) 1 0 1 0 0 (fun (_ : Empty) _ => False) (fun u => u.elim)
  (by norm_num) (by norm_num) le_rfl le_rfl (fun u => u.elim) (3/16) (by norm_num) η ρ hρ ht
end Cut

-- The first term need not decrease with radius. To obtain a uniform
-- far-site estimate, relax the event before invoking the speed bound.
example : speedTerm 2 1 1 < speedTerm 2 2 1 := by
  norm_num [speedTerm, Nat.factorial]

example {C S E V : Type} [Fintype V] {d : ℕ} {g : ShellGraph C S E}
    (G : SpeedGeometry g (2*d)) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hd : 0 < d) (T : ℝ) (hT : 0 ≤ T) (c : C) (k : C ⊕ S) (r : ℕ)
    (hr : r ≤ G.dist (.inl c) k) : infectionUpper g ψ s T c k ≤ speedTerm d r T := by
  unfold infectionUpper
  refine wordEvent_limsup_le V s hs h1 T hT _ _ ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hf := finite_speed_ordered_paths G ψ s hs h1 hd T hT n hn.2.1 c
  exact (wordEvent_mono _ (tossMass_nonneg V s hs (by positivity) hn.2.1)
    (Q := scanFar G ψ s false (.inl c) r) (fun _ hk => ⟨k,hk,hr⟩)).trans
      (hf.first_term false (.inl c) r)

