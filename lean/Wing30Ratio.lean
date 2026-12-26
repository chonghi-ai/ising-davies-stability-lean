import Wing30Second

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {d L : ℕ} {J h β : ℝ} (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hc : Compare d L J h β) {I X Y : Finset (TorusSite d L)} (τ : Spin (TorusSite d L))
    (hx : X ⊆ I) (hy : Y ⊆ I) (hd : Disjoint X Y) {t : ℝ}

include hl hJ hb hc hx hy hd

theorem log_ratio (ht : ∀ i ∈ X, ∀ j ∈ Y, Susc.corr J β i j ≤ t)
    (z : Spin (TorusSite d L)) :
    let p := pin J h β I τ
    |Real.log (prob p z (X ∪ Y)) - Real.log (prob p z X * prob p z Y)| ≤
      X.card * (Y.card * (t / (4 * rateFloor d J h β ^ 2))) := by
  let p := pin J h β I τ
  let f := fun B => Real.log (prob p z B)
  have he : |f (X ∪ Y) - f X - (f Y - f ∅)| ≤
      X.card * (Y.card * (t / (4 * rateFloor d J h β ^ 2))) := by
    apply mixed f hd
    intro i hi j hj A ha h₁ h₂
    have hn : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e.symm ▸ hj)
    exact (second_log hl hJ hb hc I τ z (hx hi) (hy hj) hn
      (ha.trans (Finset.union_subset hx hy)) h₁ h₂).trans
      (div_le_div_of_nonneg_right (ht i hi j hj) (by positivity))
  have hu : 0 < prob p z X := mass_positive J h β I X τ hx _
  have hv : 0 < prob p z Y := mass_positive J h β I Y τ hy _
  unfold f at he
  rw [prob_empty p z (pin_one _ _ _ _ _),Real.log_one,sub_zero,sub_sub] at he
  dsimp only
  rw [Real.log_mul hu.ne' hv.ne']
  exact he

theorem ratio (ht : ∀ i ∈ X, ∀ j ∈ Y, Susc.corr J β i j ≤ t)
    {ε : ℝ} (he : Real.exp (X.card * (Y.card * (t / (4 * rateFloor d J h β ^ 2)))) - 1 ≤ ε)
    (x : Spin ↥X) (y : Spin ↥Y) :
    let p := pin J h β I τ
    |Ent.mass p (fun u => (view X u,view Y u)) (x,y) -
      Ent.mass p (view X) x * Ent.mass p (view Y) y| ≤
      ε * (Ent.mass p (view X) x * Ent.mass p (view Y) y) := by
  let z := fill X (fill Y τ y) x
  have ha : view X z = x := view_fill _ _ _
  have hb' : view Y z = y := by
    funext i
    exact (fill_out _ _ _ i.val (fun h => Finset.disjoint_left.mp hd h i.property)).trans
      (congrFun (view_fill Y τ y) i)
  dsimp only
  rw [← ha,← hb',mass_union]
  exact density (mass_positive _ _ _ _ _ _ (Finset.union_subset hx hy) _)
    (mul_pos (mass_positive _ _ _ _ _ _ hx _) (mass_positive _ _ _ _ _ _ hy _))
    (log_ratio hl hJ hb hc τ hx hy hd ht z) he

end
end IsingStability.Stopped.Wing
