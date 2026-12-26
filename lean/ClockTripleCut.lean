import ClockTripleLaw

/-! # Both ways to erase a temporal cut preserve the laws -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {d : ℕ} {J h β t u v y : ℝ} {q : CubeLaws d J h β}
    {a : CubePairLaws d J h β}

variable {b : CubeTripleLaws d J h β}

def tripleLeft {A : Type} (s : Finset ℝ) : ClockTriple A s → ClockPair A s :=
  Prod.map (clockMerged s) id

def clockLeftCubes (b : CubeTripleLaws d J h β) : CubePairLaws d J h β :=
  fun R => pushMass (tripleLeft _) (b R)

def clockRightCubes (b : CubeTripleLaws d J h β) : CubePairLaws d J h β :=
  fun R => pushMass (clockDropCut _) (b R)

def CompatiblePairs.mergedFactor (ha : CompatiblePairs d J h β u q a)
    (hq : CompatibleCubes d J h β t y q) {z : ℝ}
    (hw : CompatibleCubes d J h β (t+u) z (clockMergedCubes a)) :
    ClockPast.Factor (ha.past hq) hw.past where
  read := fun _ => clockMerged _
  ends := fun _ _ => rfl
  square := fun _ _ hRS => clockMerged_clip _ (clockInclude d hRS)
  push := fun _ => rfl

theorem CompatibleTriples.left (hb : CompatibleTriples d J h β v a b)
    (hq : CompatibleCubes d J h β t y q) (ha : CompatiblePairs d J h β u q a)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    CompatiblePairs d J h β v (clockMergedCubes a) (clockLeftCubes b) := by
  obtain ⟨_,hw⟩ := ha.merged hq hu
  exact (ha.mergedFactor hq hw).transport hv (hb.as_step hq ha)

theorem CompatibleTriples.right (hb : CompatibleTriples d J h β v a b)
    (hq : CompatibleCubes d J h β t y q) (ha : CompatiblePairs d J h β u q a)
    (hv : 0 ≤ v) :
    CompatiblePairs d J h β (u+v) q (clockRightCubes b) :=
  hq.past.drop_compatible hv (ha.as_step hq) (hb.as_step hq ha)

theorem CompatibleTriples.assoc (hb : CompatibleTriples d J h β v a b) :
    clockMergedCubes (clockLeftCubes b) = clockMergedCubes (clockRightCubes b) := by
  funext R n i m U
  change pushMass (clockMerged _) (pushMass (tripleLeft _) (b R)) ⟨⟨n,i,m⟩,U⟩ =
    pushMass (clockMerged _) (pushMass (clockDropCut _) (b R)) ⟨⟨n,i,m⟩,U⟩
  rw [pushMass_trans _ _ _ (hb.1 R).2.1.summable,pushMass_trans _ _ _ (hb.1 R).2.1.summable]
  have he : clockMerged (clockBins d J h β) ∘ (tripleLeft (A := ClockCube d R) _) =
      clockMerged _ ∘ clockDropCut _ := by
    funext z
    simp [tripleLeft,clockMerged,clockDropCut,clockConcat_assoc]
  rw [he]

theorem CompatibleTriples.refinement (hb : CompatibleTriples d J h β v a b)
    (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq : CompatibleCubes d J h β t y q) (ha : CompatiblePairs d J h β u q a)
    {c e : CubePairLaws d J h β}
    (hc : CompatiblePairs d J h β v (clockMergedCubes a) c)
    (he : CompatiblePairs d J h β (u+v) q e) :
    clockLeftCubes b = c ∧ clockRightCubes b = e := by
  obtain ⟨_,hw⟩ := ha.merged hq hu
  exact ⟨compatible_pairs_eq hd hv hw (hb.left hq ha hu hv) hc,
    compatible_pairs_eq hd (add_nonneg hu hv) hq (hb.right hq ha hv) he⟩

theorem uInfinity_three_times (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t u v : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ q a b, CompatibleCubes d J h β t (uInfinity d J h β t) q ∧
      CompatiblePairs d J h β u q a ∧ CompatibleTriples d J h β v a b ∧
      CompatibleCubes d J h β (t+u) (uInfinity d J h β (t+u)) (clockMergedCubes a) ∧
      CompatibleCubes d J h β (t+u+v) (uInfinity d J h β (t+u+v))
        (clockMergedCubes (clockLeftCubes b)) := by
  obtain ⟨q,a,hq,ha,hw⟩ := uInfinity_two_times hd J h β hJ hβ t u ht hu
  obtain ⟨b,hb,_⟩ := compatible_triples_unique hd hv hq ha
  obtain ⟨_,hg⟩ := (hb.left hq ha hu hv).merged hw hv
  have hz := compatible_clock_value hd hJ hβ (add_nonneg (add_nonneg ht hu) hv) hg
  rw [hz] at hg
  exact ⟨q,a,b,hq,ha,hb,hw,hg⟩

end
end IsingStability.Stopped

