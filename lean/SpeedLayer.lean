import Lemma48
import SpeedLimit

/-!
# Reaching one site or reaching the two shared layers

All the probability bounds are uniform on admissible grids. For the
upper limits only eventual admissibility is used. The backward estimate
uses the distance to the shared layers and saves the last factor of 2d.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter
open scoped Classical

variable {C S E V : Type} [Fintype V] {d : ℕ} {g : ShellGraph C S E}
    (G : SpeedGeometry g (2*d)) (ψ : C ⊕ S ↪ V)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hd : 0 < d) (T : ℝ) (hT : 0 ≤ T) (c : C)

theorem layer_hit_far (x : C ⊕ S) (ℓ : ℕ) (hsep : ∀ u, ℓ ≤ G.dist x (.inr u))
    (U : Set (C ⊕ S)) (h : ¬ coreOnly U) : farFrom G.dist x ℓ U := by
  by_contra he
  exact h fun u hu => he ⟨.inr u, hu, hsep u⟩

include hs h1 hd hT

theorem infection_limsup_le (k : C ⊕ S) :
    limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n
      (fun a => k ∈ infection g ψ s a {.inl c})) atTop ≤ speedTerm d (G.dist (.inl c) k) T := by
  refine wordEvent_limsup_le V s hs h1 T hT _ _ ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hf := finite_speed_ordered_paths G ψ s hs h1 hd T hT n hn.2.1 c
  refine le_trans ?_ (hf.first_term false (.inl c) _)
  exact wordEvent_mono _ (tossMass_nonneg V s hs (by positivity) hn.2.1)
    fun _ hk => ⟨k,hk,le_rfl⟩

theorem infection_layer_limsup_le (ℓ : ℕ) (hsep : ∀ u, ℓ ≤ G.dist (.inl c) (.inr u)) :
    limsup (fun n : ℕ => wordEvent (tossMass V s (T/n)) n
      (fun a => ¬ coreOnly (infection g ψ s a {.inl c}))) atTop ≤ speedTerm d ℓ T := by
  refine wordEvent_limsup_le V s hs h1 T hT _ _ ?_
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hf := finite_speed_ordered_paths G ψ s hs h1 hd T hT n hn.2.1 c
  refine le_trans ?_ (hf.first_term false (.inl c) ℓ)
  exact wordEvent_mono _ (tossMass_nonneg V s hs (by positivity) hn.2.1)
    fun _ => layer_hit_far G _ _ hsep _

theorem cone_layer_eventually_le (k : C) (ℓ : ℕ) (hpos : 0 < ℓ)
    (hsep : ∀ u, ℓ ≤ G.dist (.inl k) (.inr u)) :
    ∀ᶠ n : ℕ in atTop, wordEvent (tossMass V s (T/n)) n
      (fun a => ¬ coreOnly (backCone g ψ s a {.inl k})) ≤ speedTerm d ℓ T / (↑(2*d):ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  filter_upwards [eventual_word_law V s hs h1 T hT] with n hn
  have hf := finite_speed_ordered_paths G ψ s hs h1 hd T hT n hn.2.1 k
  refine le_trans ?_ (hf.backward_gain (.inl k) m)
  exact wordEvent_mono _ (tossMass_nonneg V s hs (by positivity) hn.2.1)
    fun _ => layer_hit_far G _ _ hsep _

end
end IsingStability.Stopped
