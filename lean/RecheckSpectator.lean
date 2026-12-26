import RecheckDrop
import AppendixA

/-! # Using an untouched lattice site as the central-spin tag -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open scoped Matrix.Norms.L2Operator Classical

variable {d L : ℕ} (J h : ℝ) (i j : TorusSite d L)

def copySpin (σ : Spin (TorusSite d L)) : Spin (TorusSite d L) := Function.update σ j (σ i)

theorem copySpin_label (hj : j ≠ i) (hw : J = 0 ∨ j ∉ torusNbr i) (σ : Spin (TorusSite d L)) :
    zeroBathLabel J h i (copySpin i j σ) = zeroBathLabel J h i σ := by
  simp only [zeroBathLabel,copySpin,graphField,Function.update_of_ne (Ne.symm hj)]
  rcases hw with hj0|hw
  · simp [hj0]
  have hu : (∑ v ∈ torusNbr i, spinSign (Function.update σ j (σ i) v)) =
      ∑ v ∈ torusNbr i, spinSign (σ v) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (show v ≠ j by rintro rfl; contradiction)]
  rw [hu]

theorem copySpin_separated (hj : j ≠ i) (σ τ : Spin (TorusSite d L)) :
    copySpin i j σ ≠ fullFlip i (copySpin i j τ) := by
  intro he
  have hu := congrFun he i
  have hv := congrFun he j
  simp only [copySpin,fullFlip,Equiv.coe_fn_mk,Function.update_self,
    Function.update_of_ne hj,Function.update_of_ne (Ne.symm hj)] at hu hv
  rw [hv] at hu
  simp at hu

def zeroBathPlain : Prop :=
  ∃ ρ : Block (Spin (TorusSite d L)), IsState ρ ∧ ρ * ρ = ρ ∧
    ∀ t : ℝ, 0 ≤ t →
    let D := flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i
    traceNorm (D ρ) = diamondSize D ∧ IsGreatest (traceBall D) (diamondSize D)

theorem zeroBath_spectator (hj : j ≠ i) (hw : J = 0 ∨ j ∉ torusNbr i) :
    zeroBathPlain J h i := by
  let B := ↥(zeroBathLabels J h i)
  let _ : Nonempty B := ⟨⟨_,zeroBathLabels_mem J h i (fun _ => true)⟩⟩
  obtain ⟨f,hf⟩ := zeroBath_choose J h i
  let u : B → Unit × Spin (TorusSite d L) := fun b => ((),copySpin i j (f b))
  have hl : Function.Injective (fun b => zeroBathLabel J h i (u b).2) := by
    intro a b he
    dsimp only [u] at he
    rw [copySpin_label J h i j hj hw,copySpin_label J h i j hj hw] at he
    exact hf he
  have hu : ∀ b, ((u b).1,fullFlip i (u b).2) ∉ Set.range u := by
    rintro b ⟨a,hab⟩
    exact copySpin_separated i j hj (f a) (f b) (congrArg Prod.snd hab)
  have ht := tagged_exact J h i u hl hu (Fintype.card_coe _)
  have hs (t : ℝ) (hn : 0 ≤ t) :=
    dropUnit_attains (flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i)
      (flatState u) (ht t hn).1 (ht t hn).2.1 (ht t hn).2.2
      (by rw [zeroBath_diamond_exact J h i t hn]; exact zeroBath_diamond_max J h i t hn)
  exact ⟨_,(hs 0 le_rfl).1,(hs 0 le_rfl).2.1,fun t h₀ => (hs t h₀).2.2⟩

theorem zeroBath_plain_of_card (hl : 3 ≤ L) (hs : 2*d+1 < L^d) : zeroBathPlain J h i := by
  have hc : (closedNbr i).card < (Finset.univ : Finset (TorusSite d L)).card := by
    rw [closedNbr_card hl,Finset.card_univ,torusSite_card]
    exact hs
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  rw [closedNbr,Finset.mem_insert,not_or] at hk
  exact zeroBath_spectator J h i k hk.1 (Or.inr hk.2)

theorem zeroBath_plain_trace (hp : zeroBathPlain J h i) (t : ℝ) (ht : 0 ≤ t) :
    let D := flowLinear (torusSiteGen J h 0 0 i) t - zeroBathLimit J h i
    traceSize D = diamondSize D := by
  obtain ⟨ρ,_,_,hu⟩ := hp
  exact (hu t ht).2.csSup_eq

end
end IsingStability.Stopped
