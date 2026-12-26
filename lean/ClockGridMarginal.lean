import ClockGridVariation

/-! # The rational marginal records realize the canonical uInfinity cube laws -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

def joint (d : ℕ) (J h β : ℝ) (q : Span) (R : ℕ) : Shot d J h β R → ℝ :=
  (initial d J h β q).mass R

theorem at_top (hd : 0 < d) (J h β : ℝ) (a : Span) (R : ℕ) :
    pushMass (fun z => shot d J h β [a] R z a) ((past d J h β [a]).mass R) =
    joint d J h β a R := by
  have he : joinSpan origin (gap origin a) = a := by
    apply Subtype.ext
    dsimp [joinSpan,gap,origin]
    rw [sub_zero,zero_add,max_eq_right a.property]
  have hp : pushMass (clockMerged (clockBins d J h β))
      (((initial d J h β origin).advance (gap origin a)).mass R) =
      joint d J h β (joinSpan origin (gap origin a)) R :=
    (eraseInitial hd J h β origin (gap origin a)).push R
  rw [he] at hp
  simp only [top_shot]
  exact hp

namespace Schedule
variable (S : Schedule d J h β)

theorem marginal (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (q : Time) :
    ∃ Q, CompatibleCubes d J h β (stamp q) (uInfinity d J h β (stamp q)) Q ∧
      ∀ R : ℕ, ∃ (n : ℕ) (f : S.tower.A n → Shot d J h β R),
        pushMass f (S.tower.wt n) = clockJointMass _ (Q R) ∧
        ∀ t, S.sample R q t = f (S.tower.draw n t) := by
  let w := clockCentreValue_compatible d J h β (stamp q) (asSpan q).property
  refine ⟨w.choose,?_,fun R => ?_⟩
  · rw [← clockCentreValue_eq_limit hd _ _ _ hJ hb _ (asSpan q).property]
    exact w.choose_spec
  change ∃ (n : ℕ) (f : S.tower.A n → Shot d J h β R),
      pushMass f (S.tower.wt n) = joint d J h β (asSpan q) R ∧
      ∀ t, S.sample R q t = f (S.tower.draw n t)
  rcases (asSpan q).property.eq_or_lt with hz|hp
  · have he : asSpan q = origin := Subtype.ext hz.symm
    obtain ⟨n,f,hf,_,hs⟩ := S.finite hd R [] trivial
    exact ⟨n,f,hf.trans (congrArg (fun u => joint d J h β u R) he.symm),hs q he⟩
  obtain ⟨n,f,hf,_,hs⟩ := S.finite hd R [q] ⟨trivial,hp⟩
  refine ⟨n,(fun z => shot d J h β [asSpan q] R z (asSpan q)) ∘ f,?_,hs q (Or.inl rfl)⟩
  erw [← pushMass_trans _ _ _ (S.tower.total n).summable,hf]
  exact at_top hd _ _ _ _ _

end Schedule

end ClockGrid
end
end IsingStability.Stopped

