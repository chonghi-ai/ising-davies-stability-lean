import Peierls28Graph
import Plus27Inf
import Cut27Term

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL

variable {d n : ℕ} (hd : 2 ≤ d)

def pad (z : PhaseSite 2) : PhaseSite d :=
  fun i => if h : i.val < 2 then z ⟨i.val,h⟩ else 0

theorem pad_coord (z : PhaseSite 2) (j : Fin 2) :
    pad (d := d) z (Fin.castLE hd j) = z j := by simp only [pad,Fin.val_castLE,dite_eq_left j.isLt]

include hd
theorem pad_inj : Function.Injective (pad (d := d)) := by
  intro z w he
  funext j
  exact (pad_coord hd z j).symm.trans ((congrFun he _).trans (pad_coord hd w j))

theorem pad_cube (z : PhaseSite 2) :
    pad (d := d) z ∈ cube d n ↔ z ∈ cube 2 n := by
  rw [cube_mem,cube_mem]
  constructor
  · intro h j
    rw [← pad_coord hd z j]
    exact h _
  intro h j
  rw [pad]
  split
  · exact h _
  · simp

theorem pad_move (z : PhaseSite 2) (j : Fin 2) (b : Bool) :
    phaseMove (pad (d := d) z) (Fin.castLE hd j,b) = pad (phaseMove z (j,b)) := by
  funext i
  by_cases he : i = Fin.castLE hd j
  · subst i
    simp only [phaseMove, Function.update_self, pad_coord hd]
  simp only [phaseMove,Function.update_of_ne he]
  by_cases h : i.val < 2
  · have hn : (⟨i.val,h⟩ : Fin 2) ≠ j := fun t => he (Fin.ext (congrArg (Fin.val (n := 2)) t))
    simp [pad,h,hn]
  · simp [pad,h]

def padIndex (i : ↥(cube 2 n)) : ↥(cube d n) :=
  ⟨pad i.val, (pad_cube hd _).mpr i.property⟩

theorem padIndex_inj : Function.Injective (padIndex (n := n) hd) :=
  fun _ _ h => Subtype.ext (pad_inj hd (congrArg Subtype.val h))

def padLabel (e : SL.Label 2 n) : SL.Label d n :=
  (padIndex hd e.1, Fin.castLE hd e.2.1, e.2.2)

theorem padLabel_inj : Function.Injective (padLabel (n := n) hd) := by
  intro e l h
  have hb := congrArg (fun t : SL.Label d n => t.2.2) h
  have hj := congrArg (fun t : SL.Label d n => t.2.1.val) h
  exact Prod.ext (padIndex_inj hd (congrArg Prod.fst h)) (Prod.ext (Fin.ext hj) hb)

theorem pad_H (e : SL.Label 2 n) : padLabel hd e ∈ H d n ↔ e ∈ H 2 n := by
  rcases e with ⟨i,j,b⟩
  simp only [H_mem,padLabel,padIndex,pad_move,pad_cube hd]

theorem pad_q (e : SL.Label 2 n) : q0 (padLabel hd e) = Option.map (padIndex hd) (q0 e) := by
  rcases e with ⟨i,j,b⟩
  simp only [q0,padLabel,padIndex,pad_move]
  by_cases h : phaseMove i.val (j,b) ∈ cube 2 n
  · rw [dite_eq_left ((pad_cube hd _).mpr h),dite_eq_left h]
    rfl
  · rw [dite_eq_right (mt (pad_cube hd _).mp h),dite_eq_right h]
    rfl

theorem planar_lift (J β : ℝ) (hK : 0 ≤ β*J) (m : ℕ) :
    boxPlus 2 J β m ≤ boxPlus d J β m := by
  let i : ↥(cube 2 m) := ⟨0,zero_in _ _⟩
  have hi : (padIndex hd i).val = 0 := by
    funext j
    simp [i,padIndex,pad]
  rw [← ghost_centre J β i rfl,← ghost_centre J β _ hi]
  have hf : Function.Injective (Option.map (padIndex (n := m) hd)) := by
    rintro (_|x) (_|y) h <;> simp at h ⊢
    exact padIndex_inj hd h
  exact corr_embedded (H 2 m) (H d m) hK (Option.map (padIndex hd)) (padLabel hd)
    hf (padLabel_inj hd) (fun e he => (pad_H hd e).mpr he) (fun _ => rfl) (pad_q hd) (some i) none

end Susc.Free.Pei
end
end IsingStability.Stopped
