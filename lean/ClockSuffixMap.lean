import ClockSuffixUnique

/-! # Restriction and direct realization of a fresh increment -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {s : Finset ℝ} {p : B → Spin B → ℝ} {depth : B → ℕ} {k : ℕ}
    {last : X → Bool → Spin B} {u : ℝ} {Q : X → ℝ} {P W : X × ClockAtom B s → ℝ}

def clockSuffixRun {B X : Type} [DecidableEq B] (s : Finset ℝ) (p : B → Spin B → ℝ)
    (last : X → Bool → Spin B) (z : X × ClockRecord B s) : X × ClockAtom B s :=
  (z.1,⟨z.2,fun b => heatRun p s (clockEncode s z.2.2) (last z.1 b)⟩)

theorem clockSuffix_exists (p : B → Spin B → ℝ) (depth : B → ℕ) (k : ℕ)
    (last : X → Bool → Spin B) (hQ : 0 ≤ Q) (hm : HasSum Q 1)
    (hg : 0 ≤ clockRecordWeight (A := B) s u) (hw : HasSum (clockRecordWeight (A := B) s u) 1) :
    ∃ P, ClockSuffixLaw s p depth k last u Q P := by
  let Y := fun z : X × ClockRecord B s => Q z.1 * clockRecordWeight s u z.2
  have hz : Summable Y := hm.summable.mul_of_nonneg hw.summable hQ hg
  refine ⟨pushMass (clockSuffixRun s p last) Y,pushMass_nonneg _
    (fun z => mul_nonneg (hQ z.1) (hg z.2)),
    pushMass_one _ (by simpa only [one_mul] using hm.mul hw hz),?_,?_⟩
  · rw [pushMass_trans _ _ _ hz]
    exact pushMass_id _
  intro z h
  obtain ⟨a,rfl,_⟩ := pushMass_pos (clockSuffixRun s p last) _ z h
  exact ⟨last a.1,fun _ _ _ => rfl,clockFollow_run s p depth k _ _⟩

theorem ClockSuffixLaw.clip [Nonempty B] (h : ClockSuffixLaw s p depth k last u Q P)
    (hQ : 0 ≤ Q) (hm : HasSum Q 1) (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ s) (hu : 0 ≤ u) (e : A ↪ B) (q : A → Spin A → ℝ)
    (dA : A → ℕ) (l : ℕ) (f : X → Y) (g : Y → Bool → Spin A)
    (he : ∀ z, g (f z) = fun b => last z b ∘ e)
    (hd : ∀ a, dA a < l → depth (e a) < k)
    (hp : ∀ a, dA a < l → ∀ σ, q a (σ ∘ e) = p (e a) σ) :
    ClockSuffixLaw s q dA l g u (pushMass f Q) (pushMass (Prod.map f (clipAtom s e)) P) := by
  have hg := clockRecordWeight_one s B hs h1 hu
  refine ⟨pushMass_nonneg _ h.1,pushMass_one _ h.2.1,?_,?_⟩
  · rw [pushMass_trans _ _ _ h.2.1.summable]
    change pushMass (Prod.map f (clockClip s e) ∘ clockPastRecord s) P = _
    rw [← pushMass_trans _ _ _ h.2.1.summable,h.2.2.1,
      pushMass_prod _ _ hm.summable hg.summable hQ
        (fun _ => clockRecordWeight_nonneg s hs hu _),clockRecordWeight_clip s e hs h1 hu]
  intro z hz
  obtain ⟨a,rfl,ha⟩ := pushMass_pos (Prod.map f (clipAtom s e)) P z hz
  dsimp only [Prod.map]
  rw [he]
  exact clockContinue_clip s q dA l e p depth k hd hp _ _ _ (h.2.2.2 a ha)

theorem ClockSuffixLaw.mapPast [Nonempty B] (h : ClockSuffixLaw s p depth k last u Q P)
    (hQ : 0 ≤ Q) (hm : HasSum Q 1) (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1)
    (h1 : 1 ∈ s) (hu : 0 ≤ u) (f : X → Y) (g : Y → Bool → Spin B)
    (he : ∀ z, g (f z) = last z) :
    ClockSuffixLaw s p depth k g u (pushMass f Q) (pushMass (Prod.map f id) P) := by
  have hg := clockRecordWeight_one s B hs h1 hu
  refine ⟨pushMass_nonneg _ h.1,pushMass_one _ h.2.1,?_,?_⟩
  · rw [pushMass_trans _ _ _ h.2.1.summable]
    change pushMass (Prod.map f id ∘ clockPastRecord s) P = _
    rw [← pushMass_trans _ _ _ h.2.1.summable,h.2.2.1,
      pushMass_prod _ _ hm.summable hg.summable hQ
        (fun _ => clockRecordWeight_nonneg s hs hu _),pushMass_id]
  intro z hz
  obtain ⟨a,rfl,ha⟩ := pushMass_pos (Prod.map f id) P z hz
  dsimp only [Prod.map,id]
  rw [he]
  exact h.2.2.2 a ha

end
end IsingStability.Stopped

