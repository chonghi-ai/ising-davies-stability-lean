import Sharp29Expand

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
open Classical
variable {V L : Type}
variable (p q : L → V)

variable [Fintype V]

def zone (b : V) (A : Finset L) := Finset.univ.filter fun v => ¬Con p q A b v

theorem zone_mem (b v : V) (A : Finset L) :
    v ∈ zone p q b A ↔ ¬Con p q A b v := by simp [zone]

variable {p q} {b : V} {S : Finset V} {D B : Finset L}

theorem zone_ex (he : zone p q b D = S) : b ∉ S := by
  rw [← he,zone_mem]
  exact not_not.mpr (fun _ _ => rfl)

theorem zone_respect (he : zone p q b D = S) {e : L} (hi : e ∈ D) :
    p e ∈ S ↔ q e ∈ S := by
  rw [← he,zone_mem,zone_mem]
  apply not_congr
  exact ⟨fun h x hx => (h x hx).trans (hx e hi),fun h x hx => (h x hx).trans (hx e hi).symm⟩

variable [DecidableEq L]
theorem zone_union (hb : b ∉ S) (hi : ∀ e ∈ B, p e ∈ S ∧ q e ∈ S) :
    zone p q b (D ∪ B) = S ↔ zone p q b D = S := by
  have hn : ∀ v, Con p q D b v → Con p q (D ∪ B) b v :=
    fun _ h x hx => h x (fun e he => hx e (Finset.mem_union_left _ he))
  constructor
  · intro h
    ext v
    rw [zone_mem]
    constructor
    · intro hu
      by_contra hv
      have hc := not_not.mp (mt (zone_mem p q b v (D ∪ B)).mpr (h.symm ▸ hv))
      apply hu
      intro x hx
      let y : Spin V := fun i => if i ∈ S then true else x i
      have hy : Sat p q (D ∪ B) y := by
        intro e he
        have heq := zone_respect h he
        simp only [y,heq]
        split
        · rfl
        rename_i hk
        exact hx e ((Finset.mem_union.mp he).resolve_right (fun hu => hk (hi e hu).2))
      simpa [y,hb,hv] using hc y hy
    exact fun hv hc => (zone_mem p q b v _).mp (h.symm ▸ hv) (hn _ hc)
  intro h
  ext v
  rw [zone_mem]
  constructor
  · intro hu
    rw [← h,zone_mem]
    exact fun hc => hu (hn _ hc)
  intro hv hc
  let x : Spin V := fun i => decide (i ∈ S)
  have hx : Sat p q (D ∪ B) x := by
    intro e he
    rcases Finset.mem_union.mp he with hd | hd
    · simp only [x,zone_respect h hd]
    simp [x,(hi e hd).1,(hi e hd).2]
  simpa [x,hb,hv] using hc x hx

variable [DecidableEq V]

theorem zone_outside (he : zone p q b D = S) {H : Finset L}
    (hd : D ⊆ H \ inner p q H S) :
    ∀ e ∈ D, p e ∉ S ∧ q e ∉ S := by
  intro e hi
  have hc := zone_respect he hi
  obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp (hd hi)
  exact ⟨fun h => hv (Finset.mem_filter.mpr ⟨hu,h,hc.mp h⟩),
         fun h => hv (Finset.mem_filter.mpr ⟨hu,hc.mpr h,h⟩)⟩

end
end IsingStability.Stopped.Susc.Free.SL.FK
