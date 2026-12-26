import Minus31Fiber
import Minus31Bad

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {d R s N : ℕ}

theorem safe (A : Finset (Label d R)) (hs : s ≤ R) (hg : ¬ (block A s).Nonempty) :
    origin d R ∈ FK.zone p0 q0 none A ∧
      E d R s ⊆ FK.inner p0 q0 (H d R) (FK.zone p0 q0 none A) := by
  have hv : ∀ i : Vertex d R, SL.inside s i → i ∈ FK.zone p0 q0 none A :=
    fun i hi => (FK.zone_mem _ _ _ _ _).mpr fun h => hg ⟨i,(at_block _ _).mpr ⟨hi,h⟩⟩
  refine ⟨hv _ (zero_in _ _),?_⟩
  intro e he
  obtain ⟨ha,hp,hq⟩ := (E_mem e).mp he
  exact Finset.mem_filter.mpr ⟨ha,hv _ hp,hv _ ((in_target hs e).mpr hq)⟩

theorem same_filter {X : Type} (s : Finset X) (p : X → Prop)
    (h₁ h₂ : DecidablePred p) : @Finset.filter X p h₁ s = @Finset.filter X p h₂ s := by
  rw [Subsingleton.elim h₁ h₂]

theorem negative {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 0 < N)
    (he : R = 4*N^2) (hv : Fintype.card (Vertex d R) < 2^N)
    (hg : 2*(d:ℝ)*Real.log (max 1 (FK.act K) * (Fintype.card (Label d R) + (1:ℝ))) ≤ h*N) :
    mean (energy p0 q0 K h (E d R (2*N^2))) (obs d R) -
    fixMean (energy p0 q0 K h (H d R)) none (obs d R) ≤
    2 * (((R:ℝ)+1)*(Fintype.card (Vertex d R)+(1:ℝ))*Real.exp (-h*N^2)) := by
  apply compare p0 q0 none (H d R) hK hh (origin d R) (E d R (2*N^2))
    (fun A => (block A (2*N^2)).Nonempty) (fun A _ => safe A (by omega))
  apply le_trans _ (bad_bound (FK.act_nn hK) hh hn he hv hg)
  apply le_of_eq
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  unfold bad all
  apply same_filter

end
end IsingStability.Stopped.Susc.Free.SL.Minus



