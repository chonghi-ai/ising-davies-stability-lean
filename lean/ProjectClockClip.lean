import ProjectClockNested

/-!
# Deletion of unused rings

A marked record contains a variable number of ordered sites and marks.
Deleting all null rings does not change the attainable set.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

abbrev ClockRecord (A : Type) (s : Finset ℝ) := Σ n : ℕ, (Fin n → A) × (Fin n → ↥s)

variable {A B C : Type} (s : Finset ℝ)

def clockEmpty : ClockRecord A s := ⟨0,Fin.elim0,Fin.elim0⟩

abbrev clockAppend (a : ClockRecord A s) (i : A) (m : ↥s) : ClockRecord A s :=
  ⟨a.1+1,Fin.snoc a.2.1 i,Fin.snoc a.2.2 m⟩

theorem clockAppend_eq (a b : ClockRecord A s) (i j : A) (m v : ↥s) :
    clockAppend s a i m = clockAppend s b j v ↔ a = b ∧ i = j ∧ m = v := by
  constructor
  · rcases a with ⟨n,u,p⟩
    rcases b with ⟨k,w,r⟩
    intro h
    have e : n+1 = k+1 := congrArg Sigma.fst h
    have he := Nat.succ.inj e
    subst k
    have hh : (Fin.snoc (α := fun _ => A) u i, Fin.snoc (α := fun _ => ↥s) p m) =
        (Fin.snoc w j, Fin.snoc r v) := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨hu,hp⟩ := Prod.mk.inj hh
    have h₁ : (i,u) = (j,w) := (Fin.snocEquiv (n := n) (fun _ => A)).injective hu
    have h₂ : (m,p) = (v,r) := (Fin.snocEquiv (n := n) (fun _ => ↥s)).injective hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

def clockPush (a : ClockRecord A s) (i : Option A) (m : ↥s) : ClockRecord A s :=
  match i with
  | none => a
  | some j => clockAppend s a j m

def clockDelete : {n : ℕ} → (Fin n → Toss A s) → ClockRecord A s
  | 0, _ => clockEmpty s
  | n+1, a => clockPush s (clockDelete (n := n) (Fin.init a))
      (a (Fin.last n)).1 (a (Fin.last n)).2

theorem clockDelete_snoc {n : ℕ} (a : Fin n → Toss A s) (t : Toss A s) :
    clockDelete s (Fin.snoc a t) = clockPush s (clockDelete s a) t.1 t.2 := by
  rw [clockDelete, Fin.init_snoc, Fin.snoc_last]

def clockClip (e : A ↪ B) (a : ClockRecord B s) : ClockRecord A s :=
  clockDelete s (readClock e s ∘ clockEncode s a.2)

theorem clockEncode_append (a : ClockRecord A s) (i : A) (m : ↥s) :
    clockEncode s (clockAppend s a i m).2 =
      Fin.snoc (clockEncode s a.2) ((some i,m) : Toss A s) := by
  change clockEncode s (Fin.snoc a.2.1 i, Fin.snoc a.2.2 m) = _
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [clockEncode]

theorem clockClip_append (e : A ↪ B) (a : ClockRecord B s) (i : B) (m : ↥s) :
    clockClip s e (clockAppend s a i m) =
      clockPush s (clockClip s e a) (clockSite e (some i)) m := by
  unfold clockClip
  have hh : readClock e s ∘ (Fin.snoc (clockEncode s a.2) ((some i,m) : Toss B s)) =
      Fin.snoc (readClock e s ∘ clockEncode s a.2) (readClock e s (some i,m)) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  rw [clockEncode_append,hh,clockDelete_snoc]
  rfl

theorem clockDelete_states [DecidableEq A] (p : A → Spin A → ℝ) (depth : A → ℕ)
    (k : ℕ) {n : ℕ} (a : Fin n → Toss A s) :
    clockStates s p depth k (clockEncode s (clockDelete s a).2) =
      clockStates s p depth k a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨⟨i,m⟩,a⟩,rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Toss A s)).surjective a
    change clockStates _ _ _ _ (clockEncode s (clockDelete s (Fin.snoc a (i,m))).2) =
      clockStates s p depth k (Fin.snoc a (i,m))
    rw [clockDelete_snoc,clockStates_snoc]
    cases i with
    | none => exact ih a
    | some j =>
      change clockStates _ _ _ _ (clockEncode s (clockAppend s (clockDelete s a) j m).2) = _
      rw [clockEncode_append,clockStates_snoc,ih]

theorem clockClip_history [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) (p : A → Spin A → ℝ) (q : B → Spin B → ℝ)
    (dA : A → ℕ) (dB : B → ℕ) (k l : ℕ)
    (hd : ∀ x, dA x < k → dB (e x) < l)
    (hp : ∀ x, dA x < k → ∀ σ, p x (σ ∘ e) = q (e x) σ)
    (a : ClockRecord B s) (U : Bool → Spin B) (hu : localHistory s q dB l (clockEncode s a.2) U) :
    localHistory s p dA k (clockEncode s (clockClip s e a).2) (fun b => U b ∘ e) := by
  change (fun b => U b ∘ e) ∈ clockStates s p dA k (clockEncode s (clockClip s e a).2)
  rw [clockClip,clockDelete_states]
  exact clockRead_history e s p q dA dB k l hd hp _ _ hu

end
end IsingStability.Stopped

