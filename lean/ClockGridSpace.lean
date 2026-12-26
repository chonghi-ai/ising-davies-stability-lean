import ClockGridPast

/-! # Temporal observations commute with every spatial restriction -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ}

theorem past_clip (l : List Span) (R S : ℕ) (hr : R ≤ S) (z : (past d J h β l).Atom S)
    (t : Span) :
    shot d J h β l R ((past d J h β l).clip R S hr z) t =
      clipAtom _ (clockInclude d hr) (shot d J h β l S z t) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [shot,shot]
    split
    · change clockMerged _ (shot d J h β l R ((past d J h β l).clip R S hr z.1) (top l),
        clipAtom _ (clockInclude d hr) z.2) = _
      rw [ih]
      exact congrFun (clockMerged_clip _ (clockInclude d hr)) (_,z.2)
    exact ih z.1 t

theorem past_refl (l : List Span) (R : ℕ) (z : (past d J h β l).Atom R) :
    (past d J h β l).clip R R le_rfl z = z := by
  have he (w : Shot d J h β R) : clipAtom _ (clockInclude d (le_refl R)) w = w := by
    rw [clockInclude_refl]
    simp [clipAtom,clockClip_id]
    rfl
  induction l with
  | nil => exact he z
  | cons a l ih => exact Prod.ext (ih z.1) (he z.2)

structure Keeps (d : ℕ) (J h β : ℝ) (l k : List Span) where
  fac : Factor (past d J h β l) (past d J h β k)
  eq : top l = top k
  shot_eq : ∀ t, seen t k → ∀ R z, shot d J h β k R (fac.read R z) t = shot d J h β l R z t

def Keeps.identity (d : ℕ) (J h β : ℝ) (l : List Span) : Keeps d J h β l l :=
  ⟨ClockPast.identity _,rfl,fun _ _ _ _ => rfl⟩


def liftAt {H G : ClockPast d J h β} (F : Factor H G) (hd : 0 < d) (u v : Span) (he : u = v) :
    Factor (H.advance u) (G.advance v) := by
  subst v
  exact F.extend hd u.property (H.exists_step u.property).choose_spec
    (G.exists_step u.property).choose_spec

theorem liftAt_read {H G : ClockPast d J h β} (F : Factor H G) (hd : 0 < d)
    (u v : Span) (he : u = v) (R : ℕ) (z : (H.advance u).Atom R) :
    (liftAt F hd u v he).read R z = (F.read R z.1,z.2) := by
  subst v
  rfl

def Keeps.advance {l k : List Span} (F : Keeps d J h β l k) (hd : 0 < d) (a : Span) :
    Keeps d J h β (a::l) (a::k) := by
  have he : gap (top l) a = gap (top k) a := congrArg (fun t => gap t a) F.eq
  refine ⟨liftAt F.fac hd _ _ he,rfl,fun t ht R z => ?_⟩
  rw [shot,shot]
  have he1 : ((liftAt F.fac hd _ _ he).read R z).1 = F.fac.read R z.1 :=
    congrArg Prod.fst (liftAt_read F.fac hd _ _ he R z)
  have he2 : ((liftAt F.fac hd _ _ he).read R z).2 = z.2 :=
    congrArg Prod.snd (liftAt_read F.fac hd _ _ he R z)
  erw [he1,he2]
  split
  · rw [F.shot_eq _ (seen_top _),F.eq]
  rename_i hne
  exact F.shot_eq _ ((show t = a ∨ seen t k from ht).resolve_left
    (fun h => hne (congrArg Subtype.val h))) _ _

end ClockGrid
end
end IsingStability.Stopped

