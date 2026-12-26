import Dual28Parity

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A B : Finset Bond} {n : ℕ} {x y : PhaseSite 2 → Bool}

def Touched (n : ℕ) (A : Finset Bond) :=
  ∀ e ∈ A, e.1 ∈ cube 2 n ∨ tip e ∈ cube 2 n

def Wall (x : PhaseSite 2 → Bool) (A : Finset Bond) : Prop :=
  ∀ e : Bond, x e.1 ≠ x (tip e) ↔ e ∈ A

theorem touched_of_diff (hx : ∀ z, z ∉ cube 2 n → x z = true)
    {e : Bond} (he : x e.1 ≠ x (tip e)) : e.1 ∈ cube 2 n ∨ tip e ∈ cube 2 n := by
  by_contra! h
  exact he ((hx _ h.1).trans (hx _ h.2).symm)

theorem wall_exists (hx : ∀ z, z ∉ cube 2 n → x z = true) :
    ∃ A : Finset Bond, Wall x A := by
  refine ⟨((cube 2 (n+1)) ×ˢ (Finset.univ : Finset (Fin 2))).filter
    (fun e => x e.1 ≠ x (tip e)),fun e => ?_⟩
  rw [Finset.mem_filter,Finset.mem_product]
  refine ⟨fun h => ⟨⟨?_,Finset.mem_univ _⟩,h⟩,fun h => h.2⟩
  rw [cube_mem]
  intro j
  rw [abs_le]
  rcases touched_of_diff hx h with hc | hc
  · have ht := abs_le.mp ((cube_mem _).mp hc j)
    omega
  have ht := abs_le.mp ((cube_mem _).mp hc j)
  have hk := abs_lt.mp (phaseMove_range e.1 (e.2,true) j)
  unfold tip at ht
  omega

theorem hit_eq (A : Finset Bond) (e : Bond) (a b : Bool) :
    hit A e = (a ^^ b) ↔ (a ≠ b ↔ e ∈ A) := by
  cases a <;> cases b <;> simp [hit]

theorem wall_closed (h : Wall x A) : Closed A := by
  have hu (e : Bond) := (hit_eq A e (x e.1) (x (tip e))).mpr (h e)
  intro v
  have hx : ∀ a b c d : Bool, (((a ^^ b) ^^ (c ^^ d)) ^^ ((a ^^ c) ^^ (b ^^ d))) = false := by
    decide
  simp only [parity,hu,arc,Bool.false_eq_true,ite_false,ite_true,tip_h,tip_v]
  exact hx _ _ _ _

theorem wall_resid (h : Wall x A) (g : Wall y B) (hs : B ⊆ A) :
    Wall (fun z => !(x z ^^ y z)) (A \ B) := by
  intro e
  rw [← hit_eq,hit_sdiff hs,(hit_eq A e _ _).mpr (h e),(hit_eq B e _ _).mpr (g e)]
  have aux : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = (!(a ^^ c) ^^ !(b ^^ d)) := by
    decide
  exact aux _ _ _ _
end
end IsingStability.Stopped.Susc.Free.Pei
