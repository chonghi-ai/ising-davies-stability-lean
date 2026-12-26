import Sharp29Zone

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

open SL.FK
variable {V : Type} [Fintype V] [DecidableEq V] 
abbrev Edges (V : Type) := Finset (V × V)

def block (A : Edges V) (b : V) := Finset.univ \ zone Prod.fst Prod.snd b A

theorem mem_block (A : Edges V) (b v : V) : v ∈ block A b ↔ Con Prod.fst Prod.snd A b v := by
  classical
  simp [block,zone_mem]

theorem self_mem (A : Edges V) (b : V) : b ∈ block A b :=
  (mem_block _ _ _).mpr fun _ _ => rfl

theorem respect (A : Edges V) (b : V) {e : V × V} (he : e ∈ A) :
    e.1 ∈ block A b ↔ e.2 ∈ block A b := by
  rw [mem_block,mem_block]
  exact ⟨fun h x hx => (h x hx).trans (hx e he),fun h x hx => (h x hx).trans (hx e he).symm⟩

theorem size {A : Edges V} (f : V → ℕ) {b o : V} (ho : o ∈ block A b) (hz : f o = 0)
    (hl : ∀ e ∈ A, f e.1 ≤ f e.2 + 1 ∧ f e.2 ≤ f e.1 + 1) :
    f b + 1 ≤ (block A b).card := by
  have hs : Finset.range (f b+1) ⊆ (block A b).image f := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_contra hm
    have hn (v : V) (hv : v ∈ block A b) : f v ≠ k :=
      fun h => hm (Finset.mem_image.mpr ⟨v,hv,h⟩)
    have h1 := hn b (self_mem _ _)
    have h2 := hn o ho
    let x : Spin V := fun v => decide (v ∈ block A b ∧ k < f v)
    have hx : Sat Prod.fst Prod.snd A x := by
      intro e he
      have h := respect A b he
      by_cases h3 : e.2 ∈ block A b
      · have h4 := h.mpr h3
        have ht : k < f e.1 ↔ k < f e.2 := by
          have := hl e he
          have := hn _ h3
          have := hn _ h4
          omega
        simp [x,h3,h4,ht]
      simp [x,h,h3]
    have hv := (mem_block _ _ _).mp ho x hx
    simp [x,ho,hz,self_mem,show k < f b by omega] at hv
  simpa using (Finset.card_le_card hs).trans (Finset.card_image_le (s := block A b) (f := f))

end
end IsingStability.Stopped.Susc.Free.Light
