import Wing30Osc
import Ent30Product
import Ent30HS

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} (J h β : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L))

def delta (y : Spin ↥I) : ℝ :=
  -β * (frozenEnergy J h I τ y - frozenEnergy 0 h I τ y)

theorem relative_identity (x : Spin (TorusSite d L)) :
    pin J h β I τ x = Real.exp (delta J h β I τ (view I x)) *
      (frozenPartition 0 h β I τ / frozenPartition J h β I τ) * pin 0 h β I τ x := by
  by_cases he : ∀ i, i ∉ I → x i = τ i
  · have h0 := pin_fill J h β I τ (view I x)
    have h1 := pin_fill 0 h β I τ (view I x)
    rw [fill_view I he] at h0 h1
    have e : Real.exp (-β * frozenEnergy J h I τ (view I x)) =
        Real.exp (delta J h β I τ (view I x)) * Real.exp (-β * frozenEnergy 0 h I τ (view I x)) := by
      rw [← Real.exp_add]
      congr 1
      unfold delta
      ring
    have hz := frozenPartition_pos 0 h β I τ
    have hz' := frozenPartition_pos J h β I τ
    rw [h0,h1,frozenGibbs,frozenGibbs,e]
    field_simp
  simp [pin,he]

def cost (d n : ℕ) (J β : ℝ) := 2 * Real.exp ((n:ℝ) * (4*d*J)*β)

theorem field_terminal (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (n : ℕ) (hn : I.card ≤ n) :
    Geo.P (Test J h β) I (cost d n J β) := by
  intro H W ht
  obtain ⟨τ,F,rfl,rfl⟩ := ht
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ (delta J h β I τ) Finset.univ_nonempty
  let Z := frozenPartition 0 h β I τ / frozenPartition J h β I τ
  have hZ : 0 < Z := div_pos (frozenPartition_pos _ _ _ _ _) (frozenPartition_pos _ _ _ _ _)
  let c := Real.exp (delta J h β I τ z) * Z
  have hc : 0 < c := mul_pos (Real.exp_pos _) hZ
  let w := (n:ℝ) * (4*d*J)*β
  have hd : ∀ y, delta J h β I τ y ≤ w + delta J h β I τ z := by
    intro y
    have hv := (oscillation hl hJ h I τ z y).trans (mul_le_mul_of_nonneg_right
      (show (I.card:ℝ) ≤ n by exact_mod_cast hn) (by positivity))
    unfold delta
    dsimp [w]
    linarith only [mul_le_mul_of_nonneg_right hv hb]
  have hr : ∀ x, pin J h β I τ x ≤ (Real.exp w * c) * pin 0 h β I τ x := by
    intro x
    rw [relative_identity]
    apply mul_le_mul_of_nonneg_right _ (pin_nn _ _ _ _ _ _)
    unfold c
    rw [← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hd _)) hZ.le
  have hs : ∀ x, pin 0 h β I τ x ≤ c⁻¹ * pin J h β I τ x := by
    intro x
    rw [le_inv_mul_iff₀ hc,relative_identity J]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hz _ (Finset.mem_univ _))) hZ.le)
        (pin_nn _ _ _ _ _ _)
  have hp := Ent.perturb _ _ I F (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _) (pin_nn _ _ _ _ _)
    (pin_one _ _ _ _ _) (mul_pos (Real.exp_pos w) hc).le (inv_pos.mpr hc).le hr hs
    (Ent.product h β I τ F)
  rw [show 2*(Real.exp w*c)*c⁻¹ = cost d n J β by change _ = 2 * Real.exp w; field_simp] at hp
  exact hp

end
end IsingStability.Stopped.Wing
