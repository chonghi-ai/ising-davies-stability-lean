import EventRead

/-! # Projection and ordered concatenation of continuously marked records -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid

variable {d R U n : ℕ}


variable {s : Finset ℝ}
variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem clockProfile_empty (x : A) : clockProfile (clockEmpty s).2.1 x = 0 := by
  simp [clockProfile_sum_rings,clockEmpty]

theorem clockProfile_append (w : ClockRecord A s) (j : A) (m : ↥s) (x : A) :
    clockProfile (clockAppend s w j m).2.1 x = clockProfile w.2.1 x + if j = x then 1 else 0 :=
  clockProfile_snoc _ _ _

theorem clockProfile_clip (e : A ↪ B) (w : ClockRecord B s) (x : A) :
    clockProfile (clockClip s e w).2.1 x = clockProfile w.2.1 (e x) := by
  refine clockRecord_induction s (fun w => clockProfile (clockClip s e w).2.1 x =
      clockProfile w.2.1 (e x)) ?_ ?_ w
  · change clockProfile (clockEmpty s).2.1 x = _
    rw [clockProfile_empty,clockProfile_empty]
  intro a ih i m
  rw [clockClip_append,clockProfile_append]
  cases h : clockSite e (some i) with
  | none =>
    have hn : i ≠ e x := by
      intro hh
      rw [hh,clockSite_hit] at h
      contradiction
    rw [ite_eq_right hn,add_zero]
    exact ih
  | some j =>
    have he := Option.some.inj ((clockSite_iff _ _ _).mp h)
    simp only [clockPush,clockProfile_snoc,ih,he,e.injective.eq_iff]

theorem clockProfile_concat (w v : ClockRecord A s) :
    clockProfile (clockConcat s w v).2.1 = clockProfile w.2.1 + clockProfile v.2.1 := by
  refine clockRecord_induction s (fun z => clockProfile (clockConcat s w z).2.1 =
      clockProfile w.2.1 + clockProfile z.2.1) ?_ ?_ v
  · funext x
    rw [clockConcat_empty,Pi.add_apply,clockProfile_empty,add_zero]
  intro a ih j m
  funext x
  rw [clockConcat_append,Pi.add_apply,clockProfile_append,clockProfile_append,ih,Pi.add_apply,
    Nat.add_assoc]

def retainEntry (hr : R ≤ U)
    (v : ClockCube d U × RingKey d × ↥s × UniformMark.Mark) :
    Option (ClockCube d R × RingKey d × ↥s × UniformMark.Mark) :=
  (clockSite (clockInclude d hr) (some v.1)).map (fun x => (x,v.2))

def retainWord (hr : R ≤ U) (w : TrueWord d U s) : TrueWord d R s :=
  w.filterMap (retainEntry hr)

theorem retainWord_append (hr : R ≤ U) (w v : TrueWord d U s) :
    retainWord hr (w ++ v) = retainWord hr w ++ retainWord hr v := List.filterMap_append

variable (F : RingKey d → ↥s → UniformMark.Mark)

theorem realWord_clip (hr : R ≤ U) (z : SiteOffsets d U) (w : ClockRecord (ClockCube d U) s) :
    retainWord hr (realWord F z w) =
      realWord F (z ∘ clockInclude d hr) (clockClip s (clockInclude d hr) w) := by
  refine clockRecord_induction s (fun w => retainWord hr (realWord F z w) =
    realWord F (z ∘ clockInclude d hr) (clockClip s (clockInclude d hr) w)) ?_ ?_ w
  · change retainWord hr (realWord F z (clockEmpty s)) =
      realWord F (z ∘ clockInclude d hr) (clockEmpty s)
    rw [realWord_empty,realWord_empty]
    rfl
  intro a ih i m
  rw [realWord_snoc,retainWord_append,ih,clockClip_append]
  cases h : clockSite (clockInclude d hr) (some i) with
  | none =>
    simp [retainWord,retainEntry,h,clockPush]
  | some j =>
    have he := Option.some.inj ((clockSite_iff _ _ _).mp h)
    simp only [clockPush,realWord_snoc,retainWord,retainEntry,List.filterMap_cons,
      List.filterMap_nil,h,Option.map_some,clockProfile_clip,Function.comp_apply]
    rw [he,latticeSite_include]

theorem realWord_concat (z : SiteOffsets d R) (w v : ClockRecord (ClockCube d R) s) :
    realWord F z (clockConcat s w v) =
      realWord F z w ++ realWord F (z + clockProfile w.2.1) v := by
  refine clockRecord_induction s (fun v => realWord F z (clockConcat s w v) =
    realWord F z w ++ realWord F (z + clockProfile w.2.1) v) ?_ ?_ v
  · rw [clockConcat_empty,realWord_empty,List.append_nil]
  intro a ih i m
  rw [clockConcat_append,realWord_snoc,realWord_snoc,ih,List.append_assoc,clockProfile_concat,
    Pi.add_apply,Pi.add_apply,Nat.add_assoc]

end ClockGrid
end
end IsingStability.Stopped

