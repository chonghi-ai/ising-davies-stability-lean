import ClockGridFinite

/-! # Ordered records and continuation between every two observation times -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

variable {R : ℕ}

def Follows (a b : Shot d J h β R) : Prop :=
  ∃ w, clockConcat _ a.1 w = b.1 ∧
    clockContinue (clockBins d J h β) (torusProb J h β) (torusDepth (clockCentre d R))
      (R+1) a.2 w b.2

theorem Follows.refl (a : Shot d J h β R) : Follows a a :=
  ⟨clockEmpty _,clockConcat_empty _ _,a.2,fun _ _ _ => rfl,rfl⟩

theorem Follows.trans {a b c : Shot d J h β R} (h1 : Follows a b) (h2 : Follows b c) :
    Follows a c := by
  obtain ⟨u,hu,hw⟩ := h1
  obtain ⟨v,hv,hz⟩ := h2
  exact ⟨clockConcat _ u v,by rw [← clockConcat_assoc,hu,hv],clockContinue_concat _ _ _ _ _ hw hz⟩

theorem Follows.ordered {a b : Shot d J h β R} (hab : Follows a b) :
    a.1.1 ≤ b.1.1 ∧ (a.1.1 = b.1.1 → a.1 = b.1 ∧
      ∀ i, torusDepth (clockCentre d R) i < R+1 → ∀ v, a.2 v i = b.2 v i) := by
  obtain ⟨⟨k,r⟩,he,W,hw,hz⟩ := hab
  have hk : a.1.1 + k = b.1.1 := congrArg Sigma.fst he
  refine ⟨by omega,fun heq => ?_⟩
  have : k = 0 := by omega
  subst k
  have hr : (⟨0,r⟩ : ClockRecord _ _) = clockEmpty _ := by
    exact congrArg (Sigma.mk (β := fun n => (Fin n → ClockCube d R) ×
      (Fin n → ↥(clockBins d J h β))) 0) (Subsingleton.elim _ _)
  rw [hr,clockConcat_empty] at he
  have hW : b.2 = W := hz
  exact ⟨he,fun i hi v => by rw [hW,hw i hi]⟩

theorem step_valid (H : ClockPast d J h β) (u : Span) (z : H.Next R)
    (hz : 0 < (H.advance u).mass R z) :
    0 < H.mass R z.1 ∧
    clockContinue (clockBins d J h β) (torusProb J h β) (torusDepth (clockCentre d R))
      (R+1) (H.terminal R z.1) z.2.1 z.2.2 := by
  have hu := pushMass_lower Prod.fst ((H.advance u).total R).summable
    ((H.advance u).nonneg R) z
  erw [H.advance_fst] at hu
  exact ⟨hz.trans_le hu, ((H.exists_step u.property).choose_spec.1 R).2.2.2 z hz⟩

theorem last_follows {a : Span} {l : List Span} (z : (past d J h β (a::l)).Atom R)
    (hz : 0 < (past d J h β (a::l)).mass R z) :
    Follows (shot d J h β l R z.1 (top l)) (shot d J h β (a::l) R z a) := by
  rw [top_shot]
  refine ⟨z.2.1,rfl,?_⟩
  rw [terminal_shot]
  exact (step_valid _ (gap (top l) a) z hz).2

end ClockGrid
end
end IsingStability.Stopped

