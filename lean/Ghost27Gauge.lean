import Ghost27Hamiltonian

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL
variable {d N r : ℕ}

/-- The ghost spin and all spins relative to it give coordinates on configurations. -/
def ungauge (d N : ℕ) : (Bool × Spin (slabBox d N)) ≃ Spin (Vertex d N) where
  toFun w := turn (fun _ => w.1) (rooted w.2)
  invFun y := (y none,fun i => if y none then y (some ((embed d N).symm i))
            else !(y (some ((embed d N).symm i))))
  left_inv w := by
    rcases w with ⟨b,x⟩
    cases b <;> simp [turn,rooted]
  right_inv y := by
    funext i
    cases i with
    | none => cases h : y none <;> simp [turn,rooted,h]
    | some i => cases h : y none <;> simp [turn,rooted,h]

theorem gauge_sign (w : Bool × Spin (slabBox d N)) (i j : Vertex d N) :
    spinSign (ungauge d N w i) * spinSign (ungauge d N w j) =
      spinSign (rooted w.2 i) * spinSign (rooted w.2 j) := by
  have h := ((sign_at i).mul (sign_at j)).2 (fun _ => w.1) (rooted w.2)
  have he : spinSign w.1 * spinSign w.1 = 1 := by cases w.1 <;> norm_num [spinSign]
  dsimp only at h
  rw [he,one_mul] at h
  exact h

theorem gauge_log (J β : ℝ) (w : Bool × Spin (slabBox d N)) :
    logWt p0 q0 (β*J) (H d N) (ungauge d N w) = -β * slabBoxHamiltonian J true w.2 := by
  rw [← rooted_log]
  simp only [logWt,gauge_sign]

theorem gauge_obs (w : Bool × Spin (slabBox d N)) (i : ↥(cube d N)) :
    spinSign (ungauge d N w (some i)) * spinSign (ungauge d N w none) =
      spinObs (embed d N i) w.2 := by
  rw [gauge_sign,rooted,rooted,spinObs]
  simp [spinSign]

end Susc.Free.SL
end
end IsingStability.Stopped
