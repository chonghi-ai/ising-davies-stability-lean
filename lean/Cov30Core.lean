import Cov30Field

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (S : Finset V) (g : V → ℝ)

def Compare (J : V → V → ℝ) (S : Finset V) (h : V → ℝ) :=
  ∀ g : V → ℝ, ∀ o ∈ S, 0 ≤ mag J S (g+h) o + mag J S (-g+h) o ∧
    mag J S (g+h) o + mag J S (-g+h) o ≤ 2 * mag J S h o

theorem compare_lower {h : V → ℝ} (hc : Compare J S h) {o : V} (ho : o ∈ S) :
    mag J S (g-h) o ≤ mag J S (g+h) o := by
  have he := (hc g o ho).1
  rw [show -g+h = -(g-h) by abel,mag_neg] at he
  linarith

theorem odds_le {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hc : ∀ H : ℝ, 0 < H → val (u*H) + val (v*H⁻¹) ≤ 2*val w) : u*v ≤ w^2 := by
  have he := hc (w/u) (by positivity)
  rw [mul_div_cancel₀ _ hu.ne',inv_div] at he
  have hm : v * (u/w) ≤ w :=
    (val_order (by positivity) hw).mp (by linarith only [he])
  rw [← mul_div_assoc,div_le_iff₀ hw] at hm
  linarith only [hm]

theorem coord_monotone {i o : V} (hc : cond J S g i false o ≤ cond J S g i true o)
    {t : ℝ} (ht : 1 ≤ t) :
    coord J S g i o 1 ≤ coord J S g i o t := by
  have hu := odds_pos J S g i
  have : 0 < t := by linarith
  exact mix_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_left ht hu.le) hc

theorem pair_step {f h : V → ℝ} {i o : V} {t : ℝ} (ht : 1 ≤ t)
    (hg : cond J S g i false o ≤ cond J S g i true o)
    (hf : cond J S f i false o ≤ cond J S f i true o)
    (hself : ∀ H : ℝ, 0 < H → coord J S g i i H + coord J S f i i H⁻¹ ≤
      2 * coord J S h i i 1)
    (hbase : ∀ H : ℝ, 0 < H → 0 ≤ coord J S g i o H + coord J S f i o H⁻¹ ∧
      coord J S g i o H + coord J S f i o H⁻¹ ≤ 2 * coord J S h i o 1)
    (hpin : cond J S g i true o + cond J S f i true o ≤ 2 * cond J S h i true o) :
    0 ≤ coord J S g i o t + coord J S f i o t ∧
    coord J S g i o t + coord J S f i o t ≤ 2 * coord J S h i o t := by
  constructor
  · have hb := (hbase 1 one_pos).1
    rw [inv_one] at hb
    exact hb.trans (add_le_add (coord_monotone J S g hg ht) (coord_monotone J S f hf ht))
  simp only [coord_self,mul_one] at hself
  have hu := odds_pos J S g i
  have hv := odds_pos J S f i
  have hw := odds_pos J S h i
  have htp : 0 < t := by linarith
  obtain ⟨H,hH,h₁,h₂⟩ := odds_shift hu hv hw (odds_le hu hv hw hself)
    (div_nonneg (sub_nonneg.mpr ht) (by positivity : 0 ≤ 1+t*odds J S h i))
  have ha := (hbase H hH).2
  have hb := alpha_bounds hw ht
  have h₃ := mix_upper hu hw ht hH hg h₁
  have h₄ := mix_upper hv hw ht (inv_pos.mpr hH) hf h₂
  unfold coord at ha ⊢
  rw [mul_one] at ha
  rw [mix_ref hw ht]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left ha hb.1,mul_le_mul_of_nonneg_left hpin hb.2]

end
end IsingStability.Stopped.DSS
