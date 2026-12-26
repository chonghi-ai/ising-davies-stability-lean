import Rows29Local

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section

variable {d L r n : ℕ} {K : ℝ} {S : Finset (PhaseSite d)}
variable (hl : 3 ≤ L) (hr : 2*r+1 < L)

include hl hr
theorem pair_power (hK : 0 ≤ K) (hs : S ⊆ cube d r) (h0 : 0 ∈ S)
    (i j : TorusSite d L) (hn : n*(d*r+1) ≤ torusDepth i j) :
    pair K (periodic d L) i j ≤ phi S K ^ n := by
  induction n generalizing i j with
  | zero => rw [pow_zero]; exact pair_le_one _ _ _ _
  | succ n ih =>
    let a := place r hl (0 : PhaseSite d)
    let A := S.image (place r hl)
    obtain ⟨z,rfl⟩ := (torusTranslation a i).surjective j
    rw [shift_pair]
    have hz := hn.trans (shift_depth hl a i z)
    rw [Nat.succ_mul] at hz
    have ha : a ∈ A := Finset.mem_image_of_mem _ h0
    have hb (x : TorusSite d L) (hx : x ∈ A) : torusDepth a x ≤ d*r := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact place_depth hl hr.le (hs hy)
    have he : z ∉ A := fun h => by have := hb z h; omega
    have step (e : TorusSite d L × TorusSite d L) (hu : e ∈ exits A) :
        n*(d*r+1) ≤ torusDepth e.2 z := by
      obtain ⟨h₁,h₂,_⟩ := Finset.mem_filter.mp hu
      have ht := (torusDepth_step a e.1 e.2 h₂).trans
        (Nat.succ_le_succ (hb e.1 (Finset.mem_product.mp h₁).1))
      have hc := hz.trans (torusDepth_triangle hl a e.2 z)
      omega
    refine (torus_cut hl hK A a z ha he).trans ?_
    rw [pow_succ']
    calc
      _ ≤ ∑ e ∈ exits A, Real.tanh K * pair K (withinEdges A) a e.1 * phi S K ^ n :=
        Finset.sum_le_sum fun e hu => mul_le_mul_of_nonneg_left (ih _ _ (step e hu))
          (mul_nonneg (tanh_bounds hK).1 (pair_nonneg hK _ _ _))
      _ = _ := by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        exact congrArg (· * phi S K ^ n) (price_place hl hr hs h0 K)

omit hl hr in
theorem free_power (hK : 0 ≤ K) (hs : S ⊆ cube d r) (h0 : 0 ∈ S)
    (z : PhaseSite d) (i : Fin d) (hn : n*(d*r+1) ≤ (z i).natAbs) :
    G K z ≤ phi S K ^ n := by
  have hu : Filter.Tendsto (fun m => finiteCorr K (cube d m) 0 z)
      Filter.atTop (nhds (G K z)) := by simpa using cube_tendsto hK 0 z
  apply le_of_tendsto hu
  filter_upwards [in_cubes z,Filter.eventually_ge_atTop r] with m hm hmr
  have hL : 3 ≤ 2*m+3 := by omega
  have he := cube_periodic (J := 1) (β := K) (by simpa using hK)
    hL (by omega : 2*m+1 ≤ 2*m+3) 0 z
  rw [mul_one,← periodic_pair,mul_one] at he
  exact he.trans (pair_power hL (by omega) hK hs h0 _ _ (hn.trans
    (place_lower hL (by omega : 2*m+1 ≤ 2*m+3) hm i)))

end
end IsingStability.Stopped.Susc.Free.SL
