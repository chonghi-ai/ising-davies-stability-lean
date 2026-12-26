import InfluenceTorus
import ChartOsc

/-!
# Attainment by a single neighbouring spin flip

Fix any site. Realise a maximising count by choosing that many plus
neighbours and flipping a remaining minus neighbour. All spins outside
the neighbourhood can initially be minus.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V : Type} [DecidableEq V] {d b : ℕ}

theorem fullFlip_indicator_sum (S : Finset V) (k : V) (hk : k ∈ S) (σ : Spin V) :
    (∑ i ∈ S, if σ i ≠ fullFlip k σ i then (1:ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single_of_mem k hk]
  · cases he : σ k <;> simp [fullFlip, he]
  · intro i _ hi
    simp [fullFlip, hi]

theorem plusCount_flip_witness (S : Finset V) {n : ℕ} (h : n < S.card) :
    ∃ k ∈ S, ∃ σ : Spin V, plusCount S σ = n ∧ plusCount S (fullFlip k σ) = n+1 := by
  obtain ⟨T,ht,hc⟩ := Finset.exists_subset_card_eq h.le
  obtain ⟨k,hk,hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt h)
  let σ : Spin V := fun i => decide (i ∈ T)
  have e : S.filter (fun i => σ i = true) = T := by
    ext i
    simp only [Finset.mem_filter, σ, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun hi => ht hi)
  have e' : S.filter (fun i => fullFlip k σ i = true) = insert k T := by
    ext i
    by_cases hi : i = k
    · subst i
      simp [hk, fullFlip, σ, hk']
    · rw [Finset.mem_filter, Finset.mem_insert]
      simp [fullFlip, σ, hi]
      exact fun hu => ht hu
  exact ⟨k,hk,σ,by rw [plusCount,e,hc],by rw [plusCount,e',Finset.card_insert_of_notMem hk',hc]⟩

theorem torus_influence_sharp (hd : 1 ≤ d) (hb : 3 ≤ b) (J h β : ℝ)
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (x : TorusSite d b) :
    IsGreatest {a : ℝ | ∃ k ∈ torusNbr x, ∃ σ : Spin (TorusSite d b),
      |torusProb J h β x σ - torusProb J h β x (fullFlip k σ)| = a}
      (influenceMax d J h β) := by
  constructor
  · obtain ⟨n,hn,he⟩ := influenceMax_attained hd J h β hJ hβ
    obtain ⟨k,hk,σ,e,e'⟩ :=
      plusCount_flip_witness (torusNbr x) (show n < (torusNbr x).card by
        rw [torusNbr_card hb]; exact hn)
    refine ⟨k,hk,σ,?_⟩
    unfold torusProb
    rw [graphProb_count torusNbr J h β x (torusNbr_card hb x),
      graphProb_count torusNbr J h β x (torusNbr_card hb x), e,e',abs_sub_comm,
      ← influenceStep,he,abs_of_nonneg (influenceMax_nonneg _ _ _ _)]
  · rintro _ ⟨k,hk,σ,rfl⟩
    have hh := torus_influence_max hb J h β hJ hβ x σ (fullFlip k σ)
    rwa [fullFlip_indicator_sum _ k hk, mul_one] at hh

end
end IsingStability.Stopped

