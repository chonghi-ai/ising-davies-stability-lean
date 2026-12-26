import Geo30Product
import Geo30Split
import Geo30Scale

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L a M : ℕ} {p b : ℝ}

theorem boxes (hd : 0 < d) (hM : 256 ≤ M)
    (hsmall : ∀ m ≥ M, ∀ u : ℕ, u ≤ m^d →
      Real.exp ((u:ℝ)^2/(4*p^2)*(1/2)^(width m / a))-1 ≤ 1/(m.sqrt:ℝ))
    (hb : 0 < b)
    {Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}
    (hn : ∀ I A W, Test I A W → ∀ x, 0 ≤ W x)
    (ht : ∀ I : Finset (TorusSite d L), I.card ≤ M^d → P Test I b)
    (hs : Step p a Test) (s : Fin d → ℕ) (I : Finset (TorusSite d L))
    (hI : ∀ i, Arc I i (s i)) : P Test I (cost M b s) := by
  have h0 : 0 < M := by omega
  suffices key : ∀ n : ℕ, ∀ v : Fin d → ℕ, (∑ i, v i) = n →
      ∀ J : Finset (TorusSite d L), (∀ i, Arc J i (v i)) → P Test J (cost M b v) from
    key _ s rfl I hI
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv J hJ
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ v
      (show (Finset.univ : Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩)
    have hj' : ∀ i, v i ≤ v j := fun i => hj i (Finset.mem_univ i)
    rcases lt_or_ge (v j) M with hl|hm
    · exact mono hn (cost_low h0 hb v) (ht J (card_box hJ (fun i => (hj' i).trans hl.le)))
    have hlt := (shorter (show 0 < v j from h0.trans_le hm)).trans_eq hv
    apply mono hn (cost_step hM hb hm)
    apply merge hn hs (hM.trans hm) (hJ j) (hsmall _ hm J.card (card_box hJ hj'))
      (hb.trans_le (cost_low h0 hb _))
    intro B hB ha
    exact ih _ hlt _ rfl B (lengths hJ hB ha)

theorem uniform (hd : 0 < d) (hp : 0 < p) (ha : 0 < a)
    (base : ℕ → ℝ) (hb : ∀ n, 0 < base n) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 3 ≤ L →
      ∀ Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop,
      (∀ I A W, Test I A W → ∀ x, 0 ≤ W x) →
      (∀ I n, I.card ≤ n → P Test I (base n)) →
      Step p a Test → ∀ I, P Test I C := by
  obtain ⟨M,hM,hsmall⟩ := cutoff d hp ha
  refine ⟨base (M^d) * Real.exp ((d:ℝ)*(28/Real.sqrt M)),mul_pos (hb _) (Real.exp_pos _),?_⟩
  intro L _ Test hn ht hs I
  exact mono hn (cost_high M (hb _) (fun _ : Fin d => L))
    (boxes hd hM hsmall (hb _) hn (fun J => ht J _) hs _ I (full I))

end
end IsingStability.Stopped.Geo
