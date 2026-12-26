import Geo30Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L m n : ℕ} {I J : Finset (TorusSite d L)} {j : Fin d}

def cyclic (L u v : ℕ) : ℕ := min (u-v+(v-u)) (L-(u-v+(v-u)))

def roll (L t u : ℕ) : ℕ := if t ≤ u then u-t else u+L-t

theorem roll_lt {u t : ℕ} (ht : t ≤ L) (hu : u < L) : roll L t u < L := by
  unfold roll
  split <;> omega

theorem roll_inj {u v t : ℕ} (ht : t ≤ L) (hu : u < L) (hv : v < L)
    (h : roll L t u = roll L t v) : u = v := by
  unfold roll at h
  split_ifs at h <;> omega

theorem roll_dist {u v t : ℕ} (ht : t ≤ L) (hu : u < L) (hv : v < L) :
    cyclic L (roll L t u) (roll L t v) = cyclic L u v := by
  unfold cyclic roll
  split_ifs <;> omega

def Arc (I : Finset (TorusSite d L)) (j : Fin d) (m : ℕ) : Prop :=
  (m = L ∨ 4*m ≤ 3*L) ∧
    ∃ g : Fin L → ℕ, Function.Injective g ∧
      (∀ x y, cyclic L (g x) (g y) = coordDist x y) ∧
      (∀ x, g x < L) ∧ ∀ x ∈ I, g (x j) < m

theorem full (I : Finset (TorusSite d L)) (j : Fin d) : Arc I j L :=
  ⟨Or.inl rfl,Fin.val,Fin.val_injective,fun _ _ => rfl,fun x => x.isLt,fun x _ => (x j).isLt⟩

theorem arc_sub (ha : Arc I j m) (hs : J ⊆ I) : Arc J j m := by
  obtain ⟨hl,g,hg,he,hu,h⟩ := ha
  exact ⟨hl,g,hg,he,hu,fun x hx => h x (hs hx)⟩

theorem shifted {t : ℕ} (ht : t ≤ L) (hm : m ≤ L) (g : Fin L → ℕ)
    (hg : Function.Injective g) (he : ∀ x y, cyclic L (g x) (g y) = coordDist x y)
    (hu : ∀ x, g x < L) (h : ∀ x ∈ I, roll L t (g (x j)) < 3*m/4) : Arc I j (3*m/4) :=
  ⟨Or.inr (by omega),fun x => roll L t (g x),
    fun {x y} hx => hg (roll_inj ht (hu x) (hu y) hx),
    fun x y => (roll_dist ht (hu x) (hu y)).trans (he x y), fun x => roll_lt ht (hu x),h⟩

theorem depth (x y : TorusSite d L) (j : Fin d) : coordDist (x j) (y j) ≤ torusDepth x y :=
  Finset.single_le_sum (f := fun i => coordDist (x i) (y i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

theorem card_box {s : Fin d → ℕ} (hI : ∀ j, Arc I j (s j)) (hm : ∀ j, s j ≤ m) :
    I.card ≤ m^d := by
  choose g hinj _he _hu h using fun j => (hI j).2
  let f : ↥I → (Fin d → Fin m) := fun x j => ⟨g j (x.val j),(h j x.val x.property).trans_le (hm j)⟩
  have hi : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (funext fun j => hinj j (congrArg Fin.val (congrFun heq j)))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

end
end IsingStability.Stopped.Geo
