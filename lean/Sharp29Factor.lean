import Sharp29Zone

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [DecidableEq L] {p q} {D B : Finset L} {S : Finset V}

theorem link_union (hd : ∀ e ∈ D, p e ∉ S ∧ q e ∉ S)
    (hi : ∀ e ∈ B, p e ∈ S ∧ q e ∈ S) {i j : V} (hx : i ∈ S) (hy : j ∈ S) :
    link p q i j (D ∪ B) = link p q i j B := by
  have hh : Con p q (D ∪ B) i j ↔ Con p q B i j := by
    constructor
    · intro h x hs
      let y : Spin V := fun k => if k ∈ S then x k else true
      have he : Sat p q (D ∪ B) y := by
        intro e he
        rcases Finset.mem_union.mp he with h|h
        · simp [y,(hd e h).1,(hd e h).2]
        simp [y,(hi e h).1,(hi e h).2,hs e h]
      simpa [y,hx,hy] using h y he
    exact fun h x hs => h x (fun e he => hs e (Finset.mem_union_right _ he))
  simp only [link,hh]

variable [Fintype V] [DecidableEq V]
theorem cnt_union (hd : ∀ e ∈ D, p e ∉ S ∧ q e ∉ S)
    (hi : ∀ e ∈ B, p e ∈ S ∧ q e ∈ S) :
    cnt p q (D ∪ B) = (cnt p q D / cnt p q ∅) * cnt p q B := by
  induction B using Finset.induction_on with
  | empty => rw [Finset.union_empty,div_mul_cancel₀ _ (cnt_pos _ _ _).ne']
  | @insert e B he ih =>
    have hb : ∀ i ∈ B, p i ∈ S ∧ q i ∈ S := fun i h => hi i (Finset.mem_insert_of_mem h)
    obtain ⟨hx,hy⟩ := hi e (by simp)
    rw [show D ∪ insert e B = insert e (D ∪ B) by ext; simp,cnt_insert,cnt_insert,
      link_union hd hb hx hy,ih hb]
    ring

theorem wt_union (t : ℝ) (hd : ∀ e ∈ D, p e ∉ S ∧ q e ∉ S)
    (hi : ∀ e ∈ B, p e ∈ S ∧ q e ∈ S) :
    wt p q t (D ∪ B) = (wt p q t D / cnt p q ∅) * wt p q t B := by
  have hu : Disjoint D B :=
    Finset.disjoint_left.mpr fun i hu hv => (hd i hu).1 (hi i hv).1
  rw [wt,wt,wt,Finset.card_union_of_disjoint hu,pow_add,cnt_union hd hi]
  ring

end
end IsingStability.Stopped.Susc.Free.SL.FK
