import PathIndicators
import DiscrepancyLimit

open IsingStability.Stopped
set_option autoImplicit false
set_option pp.proofs false

#print PathwiseComparison
#print pathRun
#print selected
#print infect
#print depend
#print diffSites
#print coreOnly
#print pairBetween
#print betweenOn
#check initialPair_diff
#check initialBlocks_first
#check initialBlocks_second
#check selected_eq_none
#check selected_eq_some
#check torus_innerMap
#check torus_matchesBall
#check commonBlock_contributor
#check markedGain_witness
#check markedGain_trace_eq
#check infection_backCone_disjoint
#check infection_backCone_singleton
#check infection_split
#check backCone_split
#check infection_prefix_subset
#check backCone_suffix_subset
#check pathStep_none
#check pathStep_some
#check pathRun_tail
#check pathRun_snoc
#check pBall_local
#check markedPair_diff
#check markedPair_no_exit
#check pathRun_diff
#check pathRun_trace
#check infection_at_prefix
#check trace_at_prefix
#check pBall_between
#check pair_sandwich_miss
#check pair_sandwich_step
#check pathRun_sandwich_of_bounds
#check sandwich_at_prefix
#check agree_on_good_cone
#check pathwise_comparison
#check torus_pathwise_comparison
#check pathRun_discrepancy_mem
#check path_discrepancy_forward
#check path_discrepancy_backward
#check path_exit_indicator
#check pathRun_discrepancy_limit

section Sets
variable {C S E V : Type} (g : ShellGraph C S E) (ψ : C ⊕ S ↪ V) (s : Finset ℝ)

example (x : ↥s) (U : Set (C ⊕ S)) :
    infection g ψ s (fun _ : Fin 1 => (none,x)) U = U := by
  rw [infection_tail, infection_zero]
  rfl

example (v : V) (hv : v ∉ Set.range (innerMap g ψ)) (x : ↥s) (K : Set (C ⊕ S)) :
    backCone g ψ s (fun _ : Fin 1 => (some v,x)) K = K := by
  have h : selected g ψ (some v) = none := by
    apply (selected_eq_none g ψ _).mpr
    exact fun i he => hv ⟨i, (Option.some.inj he).symm⟩
  rw [backCone_tail, backCone_zero]
  simp only [h, depend]

-- A two-letter transmission can depend on the order of the letters.
example (j : C ⊕ S) (i k : Inner g) (hji : j ∈ innerNbr g i)
    (hik : i.val ∈ innerNbr g k) (hjk : j ∉ innerNbr g k)
    (hne : k.val ≠ j) (hki : k.val ≠ i.val) :
    k.val ∈ infect g (some k) (infect g (some i) {j}) ∧
    k.val ∉ infect g (some i) (infect g (some k) {j}) := by
  constructor
  · exact Or.inr ⟨rfl, i.val, hik, Or.inr ⟨rfl, j, hji, rfl⟩⟩
  · rintro (h|⟨he,_⟩)
    · rcases h with he|⟨_,l,hl,hlj⟩
      · exact hne he
      · exact hjk ((Set.mem_singleton_iff.mp hlj) ▸ hl)
    · exact hki he

example {n : ℕ} (a : Fin n → Toss V s) (j k : C ⊕ S) :
    j ∉ backCone g ψ s a {k} → k ∉ infection g ψ s a {j} :=
  (infection_backCone_singleton g ψ s a j k).not.mpr

example {n : ℕ} (a : Fin n → Toss V s) (k : C)
    (hK : coreOnly (backCone g ψ s a {.inl k})) {m : ℕ} (hm : m ≤ n) :
    coreOnly (backCone g ψ s (pathSuffix a hm) {.inl k}) :=
  coreOnly_subset (backCone_suffix_subset g ψ s a hm _) hK

-- A null letter can change the shared block even though it makes no write.
example {W : Type} [Fintype C] [Fintype S] [Fintype W] [DecidableEq C] [DecidableEq S]
    (J h β : ℝ) (H : EndBlock (Spin S × W)) (δ : ℝ) (x : ↥s) (y : LiveBlocks C S W) :
    pathStep g ψ s J h β H δ (none,x) y = commonRun H δ y :=
  pathStep_none g ψ s J h β H δ _ rfl y

example {W : Type} [Fintype C] [Fintype S] [Fintype W] [DecidableEq C] [DecidableEq S]
    (i : S) (y : LiveBlocks C S W) : discrepancyMass (.inr i) y = 0 :=
  discrepancyMass_shared i y
end Sets

example (c : Fin 5) (η : Label (Fin 5) (Fin 4)) (ρ : Block (Fin 4))
    (hρ : matrixTrace _ ρ = 1) :
    (∑ i, matrixTrace _ (initialBlocks c η ρ i)) = 1 :=
  (initialBlocks_trace c η ρ).trans hρ

example (j : TorusSite 1 11) :
    depthChart (torusDepth j) 4 (.inl (.inl (centerCore j 4 (by decide)))) = j :=
  centerCore_site j 4 (by decide)

example (j : TorusSite 1 11) (J h β : ℝ) :
    let g := torusShell 1 11 (by decide) j 4
    matchesBall g (comparisonBallEmbedding j 4 (by decide : 2*4+3 ≤ 13))
      (pBall g J h β) (torusProb J h β) :=
  torus_matchesBall (by decide) j 4 (by decide) (by decide) J h β

-- A full specialization with two distinct side lengths, the threshold
-- set from Lemma 4.6 and an arbitrary sequence including zero steps.
section
variable (j : TorusSite 1 11) (n : ℕ)
  (a : Fin n → Toss (TorusSite 1 13) (heatThresholds (torusProb (d := 1) (b := 13) 1 0 1)))
  (η : Label (CoreAt (torusDepth j) 4) (LayersAt (torusDepth j) 4))
  (ρ : Block (Spin (ExteriorAt (torusDepth j) 4))) (hρ : psd ρ) (ht : matrixTrace _ ρ = 1)
#check torus_pathwise_comparison (b := 13) j 4 (by decide) (by decide) (by decide)
  1 0 1 0 0 (fun (_ : Empty) _ => False) (fun u => u.elim)
  (by norm_num) (by norm_num) le_rfl le_rfl (fun u => u.elim)
  (1/16) (by norm_num) a η ρ hρ ht
end
