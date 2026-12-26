import Wing30Pin

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (p : Spin V → ℝ) (z : Spin V) (A : Finset V) (i j : V)

def hit (x : Spin V) : ℝ := if x i = z i then 1 else 0
def one := ∑ x, p x * hit z i x
def two := ∑ x, p x * (hit z i x * hit z j x)
def prob := Ent.mass p (view A) (view A z)
def after := Ent.cond p (view A) (view A z)

theorem prob_empty (hn : ∑ x, p x = 1) : prob p z ∅ = 1 := by
  simp [prob,Ent.mass,view_iff,hn]

theorem prob_insert (hp : ∀ x, 0 ≤ p x) :
    prob p z (insert i A) = prob p z A * one (after p z A) z i := by
  unfold one after prob
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc,Ent.mul_cond p _ hp]
  simp only [view_iff,Finset.forall_mem_insert,hit]
  split_ifs <;> simp_all

theorem prob_double (hp : ∀ x, 0 ≤ p x) :
    prob p z (insert i (insert j A)) = prob p z A * two (after p z A) z i j := by
  unfold two after prob
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc,Ent.mul_cond p _ hp]
  simp only [view_iff,Finset.forall_mem_insert,hit]
  split_ifs <;> simp_all

theorem mass_union (X Y : Finset V) :
    Ent.mass p (fun x => (view X x,view Y x)) (view X z,view Y z) = prob p z (X ∪ Y) := by
  simp only [prob,Ent.mass,Prod.mk.injEq,view_iff,Finset.forall_mem_union]

end
end IsingStability.Stopped.Wing
