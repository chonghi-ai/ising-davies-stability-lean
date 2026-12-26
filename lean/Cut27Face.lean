import Ghost27Directed

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d N r : ℕ}

def inside (s : ℕ) : Vertex d N → Prop
  | none => False
  | some i => i.val ∈ cube d s

def left (s : ℕ) (e : Label d N) : Vertex d N :=
  if e.1.val ∈ cube d s then p0 e else q0 e

def right (s : ℕ) (e : Label d N) : Vertex d N :=
  if e.1.val ∈ cube d s then q0 e else p0 e

def cross (d N s : ℕ) : Finset (Label d N) :=
  (H d N).filter (fun e =>
    (e.1.val ∈ cube d s ∧ phaseMove e.1.val e.2 ∉ cube d s) ∨
    (e.1.val ∉ cube d s ∧ phaseMove e.1.val e.2 ∈ cube d s))

theorem move_cube {x : PhaseSite d} (hx : x ∈ cube d r) (j : Fin d × Bool) :
    phaseMove x j ∈ cube d (r+1) := by
  apply (cube_mem _).mpr
  intro k
  have hh := abs_le.mp ((cube_mem x).mp hx k)
  have hv := abs_lt.mp (phaseMove_range x j k)
  rw [abs_le]
  omega

theorem move_out {x : PhaseSite d} (hx : x ∈ cube d r)
    {j : Fin d} {a : Bool} (hy : phaseMove x (j,a) ∉ cube d r) :
    x j = if a then (r:ℤ) else -(r:ℤ) := by
  have h := abs_le.mp ((cube_mem x).mp hx j)
  by_contra he
  apply hy
  apply (cube_mem _).mpr
  intro k
  by_cases hk : k = j
  · subst k
    simp only [phaseMove,Function.update_self,abs_le]
    cases a <;> simp only [Bool.false_eq_true,↓reduceIte] at he ⊢ <;> omega
  simpa [phaseMove,hk] using ((cube_mem x).mp hx k)

theorem in_target (hr : r ≤ N) (e : Label d N) :
    inside r (q0 e) ↔ phaseMove e.1.val e.2 ∈ cube d r := by
  unfold q0
  split
  · rfl
  rename_i h
  exact iff_of_false id fun ht => h (cube_sub d hr ht)

theorem orient (s : ℕ) (K : ℝ) (A : Finset (Label d N)) (a b : Vertex d N) :
    corr (left s) (right s) K A a b = corr p0 q0 K A a b := by
  have he : logWt (left s) (right s) K A = logWt p0 q0 K A := by
    funext x
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold left right
    split <;> ring
  rw [corr,corr,he]

theorem inside_internal (hr : r ≤ N) (e : Label d N) (he : e ∈ E d N r) :
    inside r (left r e) ∧ inside r (right r e) := by
  obtain ⟨_,hx,hy⟩ := (E_mem e).mp he
  rw [left,ite_eq_left hx,right,ite_eq_left hx]
  exact ⟨hx,(in_target hr e).mpr hy⟩

theorem touches (hr : r ≤ N) (e : Label d N) (he : e ∈ H d N) (hs : e ∉ E d N r)
    (hi : inside r (left r e) ∨ inside r (right r e)) :
    e ∈ cross d N r ∧ inside r (left r e) ∧ ¬inside r (right r e) := by
  have hk := in_target hr e
  unfold left right at hi ⊢
  split_ifs at hi ⊢ with hx
  · have hy : phaseMove e.1.val e.2 ∉ cube d r :=
      fun hy => hs ((E_mem e).mpr ⟨he,hx,hy⟩)
    exact ⟨Finset.mem_filter.mpr ⟨he,.inl ⟨hx,hy⟩⟩,hx,mt hk.mp hy⟩
  have hy := hi.resolve_right hx
  exact ⟨Finset.mem_filter.mpr ⟨he,.inr ⟨hx,hk.mp hy⟩⟩,hy,hx⟩

end
end IsingStability.Stopped.Susc.Free.SL
