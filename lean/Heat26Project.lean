import Heat26Defs

/-! # Legal histories on larger cubes predict the selected inner shot -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

theorem shield_trans (hr : R ≤ U) (hu : U ≤ V) (z : Shot d J h β V) :
    clipAtom _ (clockInclude d hr) (clipAtom _ (clockInclude d hu) z) =
      clipAtom _ (clockInclude d (hr.trans hu)) z :=
  (congrFun (clipAtom_trans (clockBins d J h β) (clockInclude d hr) (clockInclude d hu)) z).trans
    (by rw [show (clockInclude d hr).trans (clockInclude d hu) =
      clockInclude d (hr.trans hu) from Function.Embedding.ext (clockInclude_trans hr hu)])

theorem followsHeat.clip {z : Shot d J h β U} (h₁ : followsHeat z) (hr : R ≤ U) :
    followsHeat (clipAtom _ (clockInclude d hr) z) :=
  clockClip_history _ (clockInclude d hr) (torusProb J h β) (torusProb J h β)
    _ _ _ _ (clockInclude_active hr) (clockInclude_prob hr J h β) z.1 z.2 h₁

theorem Follows.clip {a b : Shot d J h β U} (h₁ : Follows a b) (hr : R ≤ U) :
    Follows (clipAtom _ (clockInclude d hr) a) (clipAtom _ (clockInclude d hr) b) := by
  obtain ⟨w,hw,hf⟩ := h₁
  refine ⟨clockClip _ (clockInclude d hr) w,?_,?_⟩
  · exact (clockClip_concat _ _ a.1 w).symm.trans (congrArg (clockClip _ _) hw)
  · exact clockContinue_clip _ (torusProb J h β) _ _ (clockInclude d hr) (torusProb J h β)
      _ _ (clockInclude_active hr) (clockInclude_prob hr J h β) _ _ _ hf

def finiteShot (w : Record d J h β R) : Shot d J h β R :=
  ⟨w,periodicEnds _ (torusProb J h β) (clockEncode _ w.2)⟩

theorem finiteShot_legal (w : Record d J h β R) : followsHeat (finiteShot w) :=
  periodic_history _ _ _ _ _

theorem finiteShot_prefix (a b : Record d J h β R) :
    Follows (finiteShot a) (finiteShot (clockConcat _ a b)) := by
  refine ⟨b,rfl,(finiteShot a).2,fun _ _ _ => rfl,?_⟩
  refine clockRecord_induction (clockBins d J h β) (fun w : Record d J h β R =>
    clockFollow _ (torusProb J h β) (torusDepth (clockCentre d R)) (R+1) (finiteShot a).2
      (clockEncode _ w.2) (finiteShot (clockConcat _ a w)).2) ?_ ?_ b
  · rw [clockConcat_empty]
    rfl
  intro w ih i m
  rw [clockFollow_append]
  refine ⟨_,ih,fun x _ c => ?_⟩
  rw [clockConcat_append]
  change periodicEnds _ (torusProb J h β)
    (clockEncode _ (clockAppend _ (clockConcat _ a w) i m).2) c x = _
  rw [clockEncode_append,periodicEnds,heatRun_snoc]
  rfl

variable {W : Prefixes Ω d J h β} {t : Ω} {x : Span}

theorem GoodPrefixes.large (hc : GoodPrefixes W t) (hr : R + layer W R t x ≤ V)
    {z : Shot d J h β V} (hz : followsHeat z) (he : z.1 = W V t x) :
    solve W R t x = clipAtom _ (clockInclude d ((Nat.le_add_right _ _).trans hr)) z := by
  let y := clipAtom _ (clockInclude d hr) z
  have hy : y.1 = W (R+layer W R t x) t x :=
    (congrArg (clockClip _ (clockInclude d hr)) he).trans (hc.clip hr x).symm
  have hn : ¬reach (Nat.le_add_right R (layer W R t x)) y.1 := by
    rw [hy]
    exact fun e => hc.shielded R x (outside_of_reach _ _ e)
  rw [← shield_trans (Nat.le_add_right _ _) hr z,predict_correct _ (hz.clip hr) hn,hy]
  rfl

theorem solve_legal (W : Prefixes Ω d J h β) (t : Ω) (R : ℕ) (x : Span) :
    followsHeat (solve W R t x) :=
  (finiteShot_legal (W (R+layer W R t x) t x)).clip (Nat.le_add_right _ _)

end ClockGrid
end
end IsingStability.Stopped
