import Rate28Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L : ℕ}

def dye (x : Fin L) : ℕ := if L%2 = 1 ∧ x.val+1=L then 2 else x.val%2

def shade (x : TorusSite d L) : ℕ := (∑ j, dye (x j)) % 3

theorem dye_lt (x : Fin L) : dye x < 3 := by
  unfold dye
  split <;> omega

theorem edge_dye (hl : 3 ≤ L) {x y : Fin L} (h : coordEdge x y) : dye x ≠ dye y := by
  unfold coordEdge coordGap at h
  unfold dye
  split_ifs <;> omega

theorem shade_ne (hl : 3 ≤ L) {x y : TorusSite d L} (h : y ∈ torusNbr x) :
    shade x ≠ shade y := by
  obtain ⟨j,hj,he⟩ := (mem_torusNbr x y).mp h
  have ha : (∑ i ∈ Finset.univ.erase j, dye (x i)) = ∑ i ∈ Finset.univ.erase j, dye (y i) :=
    Finset.sum_congr rfl fun i hi => by rw [he i (Finset.mem_erase.mp hi).1]
  unfold shade
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ha,
    ← Finset.sum_erase_add Finset.univ (fun i => dye (y i)) (Finset.mem_univ j)]
  have := edge_dye hl hj
  have := dye_lt (x j)
  have := dye_lt (y j)
  omega

def layer (d L c : ℕ) := (Finset.univ.filter fun x : TorusSite d L => shade x = c).toList

def scan (d L : ℕ) := layer d L 0 ++ (layer d L 1 ++ layer d L 2)

theorem mem_layer (i : TorusSite d L) (c : ℕ) : i ∈ layer d L c ↔ shade i = c := by
  simp [layer]

theorem scan_complete (d L : ℕ) : Complete (scan d L) := by
  have hnd (c : ℕ) : (layer d L c).Nodup := Finset.nodup_toList _
  constructor
  · simp only [scan, List.nodup_append, hnd, List.mem_append, mem_layer]
    grind
  · intro i
    simp only [scan, List.mem_append, mem_layer, shade]
    omega

end
end IsingStability.Stopped.Susc.Rate
