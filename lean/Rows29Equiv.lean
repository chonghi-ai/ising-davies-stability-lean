import Rows29Criterion

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

open Filter Topology
variable {d L r : ℕ} {J β X : ℝ} {S : Finset (PhaseSite d)}

def ChiBound (d : ℕ) (J β : ℝ) :=
  ∃ X : ℝ, ∀ L : ℕ, 3 ≤ L → chi d L J β ≤ X

def SparseChi (d : ℕ) (J β : ℝ) :=
  ∃ X : ℝ, ∃ᶠ L in atTop, chi d L J β ≤ X

def Contracting (d : ℕ) (K : ℝ) :=
  ∃ S : Finset (PhaseSite d), 0 ∈ S ∧ phi S K < 1

theorem chi_of_shape (hK : 0 ≤ β*J) (ht : Contracting d (β*J)) :
    ChiBound d J β := by
  obtain ⟨S,h0,h⟩ := ht
  obtain ⟨r,hr⟩ := ((cubes_exhaust d).eventually (eventually_ge_atTop S)).exists
  refine ⟨(↑(2*r+1 : ℕ) : ℝ)^d / (1-phi S (β*J)),fun L hl => ?_⟩
  rw [le_div_iff₀ (sub_pos.mpr h),mul_comm]
  exact chi_all hl hr h0 hK

theorem sparse_of_bound (hc : ChiBound d J β) : SparseChi d J β := by
  obtain ⟨X,hx⟩ := hc
  exact ⟨X,((eventually_ge_atTop (3:ℕ)).mono fun L hL => hx L hL).frequently⟩

theorem summable_of_sparse (hK : 0 ≤ β*J) (hs : SparseChi d J β) :
    Summable (G (d := d) (β*J)) :=
  hs.elim (fun _ h => summable_sparse hK h)

theorem shape_of_test (h : test d r (β*J) < 1) : Contracting d (β*J) :=
  ⟨cube d (r+1),zero_in _ _,(phi_test d r _).trans_lt h⟩

theorem summable_of_shape (hK : 0 ≤ β*J) (h : Contracting d (β*J)) :
    Summable (G (d := d) (β*J)) :=
  summable_of_sparse hK (sparse_of_bound (chi_of_shape hK h))

theorem iff_test (hK : 0 ≤ β*J) :
    Summable (G (d := d) (β*J)) ↔ ∃ r, test d r (β*J) < 1 :=
  ⟨fun h => (test_eventual hK h).exists,fun ⟨_,h⟩ => summable_of_shape hK (shape_of_test h)⟩

theorem iff_chi (hK : 0 ≤ β*J) : Summable (G (d := d) (β*J)) ↔ ChiBound d J β :=
  ⟨fun h => by
    obtain ⟨_,hh⟩ := (iff_test hK).mp h
    exact chi_of_shape hK (shape_of_test hh),
    fun h => summable_of_sparse hK (sparse_of_bound h)⟩

theorem iff_sparse (hK : 0 ≤ β*J) : SparseChi d J β ↔ ChiBound d J β :=
  ⟨fun h => (iff_chi hK).mp (summable_of_sparse hK h),sparse_of_bound⟩

end
end IsingStability.Stopped.Susc.Free.SL
