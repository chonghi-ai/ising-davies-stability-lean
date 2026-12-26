import ClockMeasureMixed

/-! # Every count profile is realised, including zero entries -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {A : Type} [Fintype A] [DecidableEq A]

theorem profile_exists (c : A → ℕ) : ∃ (n : ℕ) (u : Fin n → A), clockProfile u = c := by
  let B := Σ i, Fin (c i)
  let e := (Fintype.equivFin B).symm
  let u (j : Fin (Fintype.card B)) := (e j).1
  refine ⟨_,u,funext fun i => ?_⟩
  let f : {j // u j = i} ≃ {v : B // v.1 = i} := Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  let g : Fin (c i) ≃ {v : B // v.1 = i} :=
    { toFun := fun k => ⟨⟨i,k⟩,rfl⟩
      invFun := fun z => Fin.cast (congrArg c z.property) z.val.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j,k⟩,h⟩
        change j = i at h
        subst j
        rfl }
  exact (Fintype.card_congr (f.trans g.symm)).trans (Fintype.card_fin _)

def profile {s : Finset ℝ} (w : ClockRecord A s) := clockProfile w.2.1

def countsEquiv {s : Finset ℝ} {n : ℕ} (u : Fin n → A) :
    ({v : Fin n → A // clockProfile v = clockProfile u} × (Fin n → ↥s)) ≃
      {w : ClockRecord A s // profile w = clockProfile u} :=
  Equiv.ofBijective (fun p => ⟨⟨n,p.1.val,p.2⟩,p.1.property⟩) (by
    constructor
    · rintro ⟨⟨v,hv⟩,m⟩ ⟨⟨v',hv'⟩,m'⟩ he
      have h : (v,m) = (v',m') := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val he)).2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl
    · rintro ⟨⟨k,v,m⟩,hv⟩
      change clockProfile v = clockProfile u at hv
      have he : k = n := by rw [← clockProfile_sum v,hv,clockProfile_sum]
      subst k
      exact ⟨(⟨v,hv⟩,m),rfl⟩)

end ClockGrid
end
end IsingStability.Stopped
