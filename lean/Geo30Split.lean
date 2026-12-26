import Geo30Mean
import Geo30Cycle
import Geo30Linear

set_option autoImplicit false
namespace IsingStability.Stopped.Geo
noncomputable section

variable {d L a m : ℕ} {p c : ℝ} {I : Finset (TorusSite d L)} {j : Fin d}
    {Test : Finset (TorusSite d L) → ℝ → (TorusSite d L → ℝ) → Prop}

theorem split_plan (hm : 256 ≤ m) (ha : Arc I j m) : Split I j m := by
  rcases ha.1 with h|h
  · subst m
    exact cycle hm
  exact interval hm h ha

theorem merge (hn : ∀ I A W, Test I A W → ∀ x, 0 ≤ W x) (hs : Step p a Test)
    (hm : 256 ≤ m) (ha : Arc I j m)
    (hu : Real.exp ((I.card:ℝ)^2/(4*p^2)*(1/2)^(width m / a))-1 ≤ 1/(m.sqrt:ℝ))
    (hc : 0 < c)
    (ih : ∀ J ⊆ I, Arc J j (3*m/4) → P Test J c) :
    P Test I (Real.exp (3/(m.sqrt:ℝ)) * c) := by
  obtain ⟨X,Y,hA,hB⟩ := split_plan hm ha
  have hk : 16 ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have hp : 16 ≤ (m.sqrt:ℝ) := by exact_mod_cast hk
  have hpos : 0 < (m.sqrt:ℝ) := by linarith
  have he : 1/(m.sqrt:ℝ) < 1/2 := by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
  intro A W hT
  apply mean hk hc (hn I A W hT) (fun i hi => (hA i hi).2.2.1) hB
  intro i hi
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hA i hi
  exact hs I (X i) (Y i) h1 h2 h3 (width m/a)
    (fun x hx y hy => (Nat.div_mul_le_self _ _).trans (h4 x hx y hy))
    _ (by positivity) he hu c hc (ih _ Finset.sdiff_subset h5) (ih _ Finset.sdiff_subset h6) A W hT

end
end IsingStability.Stopped.Geo
