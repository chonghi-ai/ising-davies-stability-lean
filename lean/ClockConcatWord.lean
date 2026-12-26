import ProjectClockTrans
import PrefixSets

/-! # Ordered records and the exact fibre over a concatenation

The cut belongs to a finite interval of integers. Each cut gives exactly
one pair of words, including the two cuts with an empty segment. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {A B : Type} (s : Finset ℝ)

def clockConcat (a b : ClockRecord A s) : ClockRecord A s :=
  ⟨a.1+b.1, Fin.append a.2.1 b.2.1, Fin.append a.2.2 b.2.2⟩

theorem clockConcat_empty (a : ClockRecord A s) : clockConcat s a (clockEmpty s) = a := by
  rcases a with ⟨n,u,v⟩
  change (⟨n,Fin.append u (Fin.elim0 : Fin 0 → A),Fin.append v (Fin.elim0 : Fin 0 → ↥s)⟩ :
    ClockRecord A s) = _
  rw [show Fin.append u (Fin.elim0 : Fin 0 → A) = u from funext fun i => Fin.append_left _ _ i,
    show Fin.append v (Fin.elim0 : Fin 0 → ↥s) = v from funext fun i => Fin.append_left _ _ i]

theorem clockConcat_append (a b : ClockRecord A s) (i : A) (m : ↥s) :
    clockConcat s a (clockAppend s b i m) = clockAppend s (clockConcat s a b) i m := by
  simp only [clockConcat, clockAppend, Fin.append_snoc, Nat.add_succ]

theorem clockConcat_assoc (a b c : ClockRecord A s) :
    clockConcat s (clockConcat s a b) c = clockConcat s a (clockConcat s b c) := by
  refine clockRecord_induction s (fun z => clockConcat s (clockConcat s a b) z =
    clockConcat s a (clockConcat s b z)) ?_ ?_ c
  · rw [clockConcat_empty,clockConcat_empty]
  intro z ih i m
  rw [clockConcat_append,clockConcat_append,clockConcat_append,ih]

theorem clockClip_concat (e : A ↪ B) (a b : ClockRecord B s) :
    clockClip s e (clockConcat s a b) = clockConcat s (clockClip s e a) (clockClip s e b) := by
  refine clockRecord_induction s (fun z => clockClip s e (clockConcat s a z) =
    clockConcat s (clockClip s e a) (clockClip s e z)) ?_ ?_ b
  · rw [clockConcat_empty]
    exact (clockConcat_empty s _).symm
  intro z ih i m
  rw [clockConcat_append,clockClip_append,clockClip_append,ih]
  cases clockSite e (some i) with
  | none => rfl
  | some j => exact (clockConcat_append s _ _ j m).symm

theorem cellProduct_concat (a b : ClockRecord A s) :
    cellProduct s (clockConcat s a b).2.2 = cellProduct s a.2.2 * cellProduct s b.2.2 := by
  refine clockRecord_induction s (fun z : ClockRecord A s => cellProduct s (clockConcat s a z).2.2 =
    cellProduct s a.2.2 * cellProduct s z.2.2) ?_ ?_ b
  · rw [clockConcat_empty]
    have hz : cellProduct s (Fin.elim0 : Fin 0 → ↥s) = 1 := Fin.prod_univ_zero _
    change _ = _ * cellProduct s (Fin.elim0 : Fin 0 → ↥s)
    rw [hz,mul_one]
  intro z ih i m
  rw [clockConcat_append]
  change cellProduct s (Fin.snoc _ m) = _ * cellProduct s (Fin.snoc _ m)
  rw [cellProduct_snoc,cellProduct_snoc,ih,mul_assoc]

def clockSliceAt (a : ClockRecord A s) (k : Fin (a.1+1)) : ClockRecord A s × ClockRecord A s :=
  let hk : k.val ≤ a.1 := Nat.le_of_lt_succ k.isLt
  (⟨k.val,pathPrefix a.2.1 hk,pathPrefix a.2.2 hk⟩,
   ⟨a.1-k.val,pathSuffix a.2.1 hk,pathSuffix a.2.2 hk⟩)

theorem clockSliceAt_concat (a : ClockRecord A s) (k : Fin (a.1+1)) :
    clockConcat s (clockSliceAt s a k).1 (clockSliceAt s a k).2 = a := by
  have aux {n m : ℕ} (h : m = n) (u : Fin n → A) (v : Fin n → ↥s) :
      (⟨m,u ∘ Fin.cast h,v ∘ Fin.cast h⟩ : ClockRecord A s) = ⟨n,u,v⟩ := by
    subst m
    rfl
  simp only [clockConcat,clockSliceAt,path_append]
  exact aux _ _ _

theorem clockConcat_cancel {a b c d : ClockRecord A s} (hl : a.1 = c.1)
    (he : clockConcat s a b = clockConcat s c d) : (a,b) = (c,d) := by
  rcases a with ⟨n,u,v⟩
  rcases b with ⟨m,w,z⟩
  rcases c with ⟨i,x,y⟩
  rcases d with ⟨j,p,q⟩
  change n = i at hl
  subst i
  have hj : n+m = n+j := congrArg Sigma.fst he
  have hm := Nat.add_left_cancel hj
  subst j
  have hp : (Fin.append u w,Fin.append v z) = (Fin.append x p,Fin.append y q) :=
    eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
  have hu : u = x := funext fun a => by simpa using congrFun h₁ (Fin.castAdd m a)
  have hv : v = y := funext fun a => by simpa using congrFun h₂ (Fin.castAdd m a)
  have hw : w = p := funext fun a => by simpa using congrFun h₁ (Fin.natAdd n a)
  have hz : z = q := funext fun a => by simpa using congrFun h₂ (Fin.natAdd n a)
  rw [hu,hv,hw,hz]

def clockCutEquiv (a : ClockRecord A s) :
    Fin (a.1+1) ≃ {z : ClockRecord A s × ClockRecord A s // clockConcat s z.1 z.2 = a} where
  toFun i := ⟨clockSliceAt s a i,clockSliceAt_concat s a i⟩
  invFun z := ⟨z.val.1.1, Nat.lt_succ_of_le (by
    have h : z.val.1.1 + z.val.2.1 = a.1 := congrArg Sigma.fst z.property
    omega)⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (clockConcat_cancel s rfl
    ((clockSliceAt_concat s a _).trans z.property.symm))

end
end IsingStability.Stopped
