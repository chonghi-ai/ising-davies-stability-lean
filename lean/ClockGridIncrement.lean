import ClockGridNull

/-! # An exact law for the record between two rational cuts, including a cut at zero -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

namespace Schedule
variable (S : Schedule d J h β)

theorem segment (hd : 0 < d) (R : ℕ) (l : List Time) (q r : Time)
    (hl : valid (l.map asSpan)) (he : top (l.map asSpan) = asSpan q) (hr : q < r) :
    ∃ (n : ℕ) (f : S.tower.A n → ClockRecord (ClockCube d R) (clockBins d J h β)),
      pushMass f (S.tower.wt n) = clockRecordWeight _ (stamp r - stamp q) ∧
      ∀ t, S.count R t r = S.count R t q + (f (S.tower.draw n t)).1 := by
  let a := asSpan r
  let k := l.map asSpan
  have hqr := stamp_mono.mpr hr
  have hk : (top k).val < a.val := by rw [show top k = _ from he]; exact hqr
  have hv : valid (a::k) := ⟨hl,hk⟩
  have hq : seen (asSpan q) k := he ▸ seen_top _
  obtain ⟨n,F,hF,_,hrec⟩ := S.finite hd R (r::l) hv
  let H := past d J h β k
  let u := gap (top k) a
  let Z : H.Next R → ClockRecord (ClockCube d R) (clockBins d J h β) := fun z => z.2.1
  have hZ : pushMass Z ((H.advance u).mass R) = clockRecordWeight _ (stamp r - stamp q) := by
    have hm := ((H.exists_step u.property).choose_spec.1 R).record (H.total R)
    rw [pushMass_trans _ _ _ ((H.exists_step u.property).choose_spec.1 R).2.1.summable] at hm
    have he' : u.val = stamp r - stamp q := by
      dsimp [u,gap]
      rw [max_eq_right (sub_nonneg.mpr hk.le),show top k = _ from he]
    rw [← he']
    exact hm
  refine ⟨n,Z ∘ F,?_,fun t => ?_⟩
  · erw [← pushMass_trans _ _ _ (S.tower.total _).summable,hF]
    exact hZ
  let z : (past d J h β (a::k)).Atom R := F (S.tower.draw n t)
  have h1 : S.sample R r t = shot d J h β (a::k) R z a := hrec r (Or.inl rfl) t
  have h2 : S.sample R q t = shot d J h β (a::k) R z (asSpan q) := hrec q (Or.inr hq) t
  rw [top_shot] at h1
  rw [earlier_shot d J h β hv hq] at h2
  unfold count
  rw [h1,h2,show top k = _ from he]
  rfl

theorem increment (hd : 0 < d) (R : ℕ) (q r : Time) (hr : q < r) :
    ∃ (n : ℕ) (f : S.tower.A n → ClockRecord (ClockCube d R) (clockBins d J h β)),
      pushMass f (S.tower.wt n) = clockRecordWeight _ (stamp r - stamp q) ∧
      ∀ t, S.count R t r = S.count R t q + (f (S.tower.draw n t)).1 := by
  rcases (asSpan q).property.eq_or_lt with hz|hp
  · exact S.segment hd R [] q r trivial (Subtype.ext hz) hr
  exact S.segment hd R [q] q r ⟨trivial,hp⟩ rfl hr

end Schedule

end ClockGrid
end
end IsingStability.Stopped

