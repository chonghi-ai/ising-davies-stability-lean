import Cov30Split

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

def cond (i : V) (b : Bool) (o : V) :=
  if o=i then spinSign b else mag J (S.erase i) (addSpin J g i b) o

def coord (i o : V) (r : ℝ) :=
  mix (odds J S g i * r) (cond J S g i true o) (cond J S g i false o)

theorem pin_single (i o : V) (b : Bool) :
    pin J S g i b (fun x => spinSign (x o)) = cond J S g i b o := by
  by_cases he : o = i
  · simp [pin,he,E_const,cond]
  simp [pin,he,Function.update_of_ne,cond,mag]

theorem coord_self (i : V) (r : ℝ) : coord J S g i i r = val (odds J S g i * r) := by
  simp [coord,cond,spinSign,val]

theorem mag_congr {f : V → ℝ} (he : ∀ i ∈ S, g i = f i) (o : V) :
    mag J S g o = mag J S f o := by
  simp only [mag,E,total,Z,energy_congr J S g he]

theorem odds_congr {i : V} {f : V → ℝ} (he : ∀ j ∈ S.erase i, g j = f j) :
    odds J S f i = odds J S g i * Real.exp (2*(f i - g i)) := by
  have hz (b : Bool) : Z J (S.erase i) (addSpin J f i b) = Z J (S.erase i) (addSpin J g i b) := by
    rw [Z,Z,energy_congr J (S.erase i) (addSpin J f i b)
      (f := addSpin J g i b) (fun j hj => by simp [addSpin,he j hj])]
  have hu (b : Bool) : mass J S f i b =
      mass J S g i b * Real.exp ((f i - g i) * spinSign b) := by
    rw [mass,mass,hz,mul_right_comm,← Real.exp_add]
    congr 2
    ring
  rw [odds,hu,hu,mul_div_mul_comm,← Real.exp_sub]
  congr 2
  norm_num [spinSign]
  ring

theorem cond_congr {i : V} {f : V → ℝ} (he : ∀ j ∈ S.erase i, g j = f j)
    (b : Bool) (o : V) : cond J S f i b o = cond J S g i b o := by
  unfold cond
  rw [mag_congr J _ (addSpin J f i b) (f := addSpin J g i b)
    (fun j hj => by simp [addSpin,he j hj])]

variable (hs : ∀ i j, J i j = J j i) (hd : ∀ i, J i i = 0) {i : V} (hi : i ∈ S)
include hs hd hi

theorem mag_coord (o : V) {f : V → ℝ} (he : ∀ j ∈ S.erase i, g j = f j) :
    mag J S f o = coord J S g i o (Real.exp (2*(f i - g i))) := by
  rw [mag,E_split J S f hs hd hi,pin_single,pin_single,odds_congr J S g he,
    cond_congr J S g he,cond_congr J S g he]
  rfl

theorem mag_one (o : V) : mag J S g o = coord J S g i o 1 := by
  simpa only [sub_self,mul_zero,Real.exp_zero] using
    mag_coord J S g hs hd hi o (f := g) (fun _ _ => rfl)

end
end IsingStability.Stopped.DSS
