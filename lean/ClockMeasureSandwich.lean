import ClockMeasureEnrich
import ClockMeasureInvariant

/-! # Trapping an arbitrary real cut between two nearby rational times -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

open MeasureTheory
open scoped ENNReal


theorem bracket (x : Span) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p q : Time, stamp p ≤ x.val ∧ x.val < stamp q ∧ stamp q - stamp p < δ := by
  obtain ⟨q,hq,hu⟩ := between_times x.property
    (show x.val < x.val + δ/2 by linarith)
  rcases x.property.eq_or_lt with he|hp
  · let p : Time := ⟨0,le_rfl⟩
    have h0 : stamp p = 0 := by simp [stamp,asSpan,p]
    exact ⟨p,q,by linarith,hq,by linarith⟩
  obtain ⟨p,hp,hl⟩ := between_times (le_max_left 0 (x.val - δ/2))
    (max_lt hp (by linarith))
  exact ⟨p,q,hl.le,hq,by linarith [(max_lt_iff.mp hp).2]⟩

namespace Schedule
variable (S : Schedule d J h β)

theorem probe_match {x : Span} (hx : seen x (S.list 0)) (R : ℕ) (p q : Time)
    (hp : stamp p ≤ x.val) (hq : x.val < stamp q) (t : Seed)
    (hc : S.count R t p = S.count R t q) :
    S.path R t x = activeShot (S.probe R x t) := by
  obtain ⟨a,h1,h2⟩ := S.path_germ R t x
  obtain ⟨r,hr,hr'⟩ := between_times x.property (lt_min h1 hq)
  rw [← h2 r hr (lt_min_iff.mp hr').1]
  have hs := S.probe_between hx R p r hp hr.le t
  have hpr : (S.probe R x t).1.1 = (S.sample R r t).1.1 :=
    le_antisymm hs.2.ordered.1 (((S.count_mono R t (stamp_mono.mp (lt_min_iff.mp hr').2).le).trans
      hc.ge).trans hs.1.ordered.1)
  obtain ⟨h3,h4⟩ := hs.2.ordered.2 hpr
  exact Prod.ext h3.symm (funext fun v => funext fun i => (h4 i.val i.property v).symm)

theorem probe_null (hd : 0 < d) {x : Span} (hx : seen x (S.list 0)) (R : ℕ) :
    Null (fun t => S.path R t x ≠ activeShot (S.probe R x t)) := by
  intro ε hε
  let C := (Fintype.card (ClockCube d R) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  obtain ⟨p,q,hp,hq,he⟩ := bracket x (ε / (C+1)) (by positivity)
  obtain ⟨n,f,hf,hcut⟩ := S.increment hd R p q (stamp_mono.mp (hp.trans_lt hq))
  refine cover_outside S.tower n f (clockEmpty _) _ ?_ ?_
  · intro t ht hw
    have hk := hcut t
    rw [hw] at hk
    exact ht (S.probe_match hx R p q hp hq t (by simpa only [clockEmpty,Nat.add_zero] using hk.symm))
  rw [hf]
  simp only [clockRecordWeight,orderedClockMass,clockEmpty,cellProduct,pow_zero,
    Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  rw [Finset.prod_eq_one (fun i _ => Fin.elim0 i),mul_one]
  change 1 - Real.exp (-(C * (stamp q - stamp p))) ≤ ε
  have hsmall := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp he
  linarith [Real.add_one_le_exp (-(C * (stamp q - stamp p)))]

theorem probe_ae (hd : 0 < d) {x : Span} (hx : seen x (S.list 0)) (R : ℕ) :
    ∀ᵐ t ∂seedLaw, S.path R t x = activeShot (S.probe R x t) :=
  ae_iff.mpr (S.probe_null hd hx R).volume_zero

end Schedule

end ClockGrid
end
end IsingStability.Stopped
