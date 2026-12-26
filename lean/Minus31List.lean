import Sharp29Base

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical

variable {L : Type}

def record (B : Finset L) (k : ℕ) : Fin k → Option L :=
  fun i => if hi : i.val < Fintype.card ↥B then some ((Fintype.equivFin ↥B).symm ⟨_,hi⟩).val else none

theorem listed (B : Finset L) {k : ℕ} (hk : B.card ≤ k) (e : L) :
    e ∈ B ↔ ∃ i, record B k i = some e := by
  rw [← Fintype.card_coe] at hk
  constructor
  · intro he
    let i := Fintype.equivFin ↥B ⟨e,he⟩
    refine ⟨i.castLE hk,?_⟩
    simp [record,i]
    simpa using i.isLt
  rintro ⟨i,hi⟩
  unfold record at hi
  split at hi
  · rw [← Option.some.inj hi]
    exact Subtype.property _
  contradiction

theorem record_inj {A B : Finset L} {k : ℕ} (ha : A.card ≤ k) (hb : B.card ≤ k)
    (he : record A k = record B k) : A = B := by
  ext e
  rw [listed A ha,listed B hb,he]

end
end IsingStability.Stopped.Susc.Free.SL.Minus


