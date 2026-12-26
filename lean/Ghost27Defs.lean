import Free26Shell
import SlabGeoBoxLaw

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

/-- A label remembers the lattice site and direction even for a bond to the ghost. -/
abbrev Label (d N : ℕ) := ↥(cube d N) × (Fin d × Bool)
abbrev Vertex (d N : ℕ) := Option ↥(cube d N)

def p0 (e : Label d N) : Vertex d N := some e.1
def q0 (e : Label d N) : Vertex d N :=
  if h : phaseMove e.1.val e.2 ∈ cube d N then some ⟨_,h⟩ else none

/-- Keep a single positive orientation for interior bonds, and every exterior bond. -/
def H (d N : ℕ) : Finset (Label d N) :=
  Finset.univ.filter (fun e => e.2.2 = true ∨ phaseMove e.1.val e.2 ∉ cube d N)

def E (d N r : ℕ) : Finset (Label d N) :=
  (H d N).filter fun e => e.1.val ∈ cube d r ∧ phaseMove e.1.val e.2 ∈ cube d r

theorem H_mem (e : Label d N) :
    e ∈ H d N ↔ e.2.2 = true ∨ phaseMove e.1.val e.2 ∉ cube d N := by simp [H]

theorem E_mem (e : Label d N) :
    e ∈ E d N r ↔ e ∈ H d N ∧ e.1.val ∈ cube d r ∧ phaseMove e.1.val e.2 ∈ cube d r :=
  Finset.mem_filter

def embed (d N : ℕ) : ↥(cube d N) ≃ slabBox d N where
  toFun i := fun j => ⟨(i.val j + N).toNat,by
    have hk := abs_le.mp ((cube_mem i.val).mp i.property j)
    omega⟩
  invFun i := ⟨fun j => (i j).val - (N : ℤ),by
    apply (cube_mem _).mpr
    intro j
    rw [abs_le]
    omega⟩
  left_inv i := by
    apply Subtype.ext
    funext j
    dsimp only
    have hk := abs_le.mp ((cube_mem i.val).mp i.property j)
    omega
  right_inv i := by funext j; apply Fin.ext; dsimp only; omega

theorem embed_val (i : ↥(cube d N)) (j : Fin d) :
    ((embed d N i j).val : ℤ) = i.val j + N := by
  have hk := abs_le.mp ((cube_mem i.val).mp i.property j)
  change ((i.val j + N).toNat : ℤ) = _
  omega

theorem embed_zero (i : ↥(cube d N)) (hi : i.val = 0) :
    embed d N i = slabBoxCentre d N := by
  funext j
  apply Fin.ext
  have hv := embed_val i j
  rw [hi,Pi.zero_apply] at hv
  change _ = N
  omega

end Susc.Free.SL
end
end IsingStability.Stopped
