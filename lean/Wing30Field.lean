import Wing30Direct
import Wing30Relative
import Wing30Torus

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

open Susc Susc.Free Susc.Free.SL
variable {d L r a : ℕ} {J h β κ : ℝ}

def gamma (d a : ℕ) (J β : ℝ) :=
  (cost d ((Geo.explicit d a)^d) J β * Real.exp ((d:ℝ)*(28/Real.sqrt (Geo.explicit d a))))⁻¹

theorem gamma_pos (d a : ℕ) (J β : ℝ) : 0 < gamma d a J β := by
  unfold gamma cost
  positivity

theorem field_scale (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (ha : 0 < a)
    (hl : 3 ≤ L) (hr : ∀ i j : TorusSite d L, ∀ n : ℕ,
      n*a ≤ torusDepth i j → Susc.corr J β i j ≤ (1/2)^n)
    (h : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) :
    FrozenLSI J h β I τ (gamma d a J β) := by
  unfold gamma
  apply transfer J h β I τ (by unfold cost; positivity)
  exact Geo.direct_explicit hd ha (test_nn J h β) (by unfold cost; positivity)
    (fun U hn => field_terminal J h β U hl hJ hb _ hn) (field_step hl hJ hb h hr) I

theorem shell_geometric (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hr : test d r (β*J) ≤ 1/2) (hl : 3 ≤ L)
    (i j : TorusSite d L) (n : ℕ) (hn : n*(d*(r+1)+1) ≤ torusDepth i j) :
    Susc.corr J β i j ≤ (1/2)^n := by
  have hK := mul_nonneg hb hJ
  have hu : phi (cube d (r+1)) (β*J) ^ n ≤ (1/2)^n :=
    pow_le_pow_left₀ (phi_nonneg hK _) ((phi_test d r _).trans_le hr) n
  rw [← periodic_pair]
  exact (pair_all hl hK (Finset.Subset.refl _) (zero_in _ _) i j hn).trans hu

theorem shell_uniform (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hr : test d r (β*J) ≤ 1/2) (hl : 3 ≤ L)
    (h : ℝ) (I : Finset (TorusSite d L)) (τ : Spin (TorusSite d L)) :
    FrozenLSI J h β I τ (gamma d (d*(r+1)+1) J β) :=
  field_scale hd hJ hb (by omega) hl (shell_geometric hJ hb hr hl) h I τ

theorem field_uniform (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β)
    (he : ENNReal.ofReal β < criticalBeta d J) :
    ∃ g : ℝ, 0 < g ∧ ∀ h : ℝ, ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L),
      ∀ τ, FrozenLSI J h β I τ g := by
  obtain ⟨a,ha,ht⟩ := scale hJ hb he
  exact ⟨_,gamma_pos d a J β,fun h L hl => field_scale hd hJ.le hb ha hl (ht L hl) h⟩

theorem field_iff (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) :
    ENNReal.ofReal β < criticalBeta d J ↔
    ∃ g : ℝ, 0 < g ∧ ∀ h : ℝ, ∀ L, 3 ≤ L → ∀ I : Finset (TorusSite d L),
      ∀ τ, FrozenLSI J h β I τ g := by
  refine ⟨field_uniform hd hJ hb,?_⟩
  rintro ⟨g,hg,hs⟩
  exact (zero_iff hd hJ hb (le_refl (0:ℝ))).mpr (of_LSI hJ hb le_rfl hg (hs 0))

theorem shell_decay (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (hr : test d r (β*J) ≤ 1/2) (hl : 3 ≤ L) (A : Finset (TorusSite d L)) {t : ℝ} (ht : 0 ≤ t) :
    regionD J h β κ A t ≤
    (maskCost κ A + 2 * Real.sqrt (((activeSites A).card : ℝ) * Real.log (1 / rateFloor d J h β) / 2)) *
      Real.exp (-min (maskRate d J h β κ) (rateFloor d J h β * gamma d (d*(r+1)+1) J β)*t) :=
  regional hl hJ hb hk (gamma_pos _ _ _ _) (shell_uniform hd hJ.le hb hr hl h) A ht

end
end IsingStability.Stopped.Wing
