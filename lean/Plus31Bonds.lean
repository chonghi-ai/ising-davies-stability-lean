import Plus31Dual
import Plus31Reach

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {A : Edges V} {K H : ℝ}

def line (e : V × V) (x : Spin V) := spinSign (x e.1) * spinSign (x e.2)
def edge (K : ℝ) (e : V × V) (x y : Spin V) := Real.exp (K/2 * (line e x + line e y)) - 1
def bonds2 (K : ℝ) (A : Edges V) (x y : Spin V) := ∏ e ∈ A, edge K e x y
def site (h : V → ℝ) (v : V) (x y : Spin V) := Real.exp (h v * (spinSign (x v) + spinSign (y v)))
def ghosts (h : V → ℝ) (U : Finset V) (x y : Spin V) := ∏ v ∈ U, site h v x y
def layer (K : ℝ) (A : Edges V) (h : V → ℝ) (U : Finset V) (x y : Spin V) :=
  ghosts h U x y * bonds2 K A x y

theorem bonds_good (hK : 0 ≤ K) (A : Edges V) : Good (bonds2 K A) := by
  induction A using Finset.induction_on with
  | empty => simpa [bonds2,show bonds2 K (∅ : Edges V) = fun _ _ => 1 by funext x y; simp [bonds2]] using (start (V := V))
  | @insert e A he ih =>
    rw [show bonds2 K (insert e A) = fun x y => edge K e x y * bonds2 K A x y by
      funext x y;rw [bonds2,Finset.prod_insert he,bonds2]]
    exact ih.opened ((sign_at e.1).mul (sign_at e.2)) (by positivity : 0 ≤ K/2)

omit [Fintype V] in
theorem layer_insert {i : V} {U : Finset V} (K : ℝ) (A : Edges V) (h : V → ℝ) (hi : i ∉ U) :
    layer K A h (insert i U) = fun x y => site h i x y * layer K A h U x y := by
  funext x y
  rw [layer,ghosts,Finset.prod_insert hi,mul_assoc]
  rfl

theorem layer_good (hK : 0 ≤ K) (A : Edges V) {h : V → ℝ} (hh : ∀ v, 0 ≤ h v) (U : Finset V) :
    Good (layer K A h U) := by
  induction U using Finset.induction_on with
  | empty =>
    rw [show layer K A h ∅ = bonds2 K A by funext x y; simp [layer,ghosts]]
    exact bonds_good hK A
  | @insert i U hi ih =>
    rw [layer_insert K A h hi]
    exact ih.add (sign_at i) (hh i)

theorem restore (hK : 0 ≤ K) (A : Edges V) {h : V → ℝ} (hH : 0 ≤ H) (hh : ∀ v, H ≤ h v)
    (X U : Finset V) (hd : Disjoint X U) {f g : Spin V → ℝ} (hf : Sign f) (hg : Sign g) :
    (Real.cosh H ^ 2)^X.card * obs (layer K A h U) f g ≤ obs (layer K A h (X ∪ U)) f g := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert i X hi ih =>
    obtain ⟨h1,h2⟩ := Finset.disjoint_insert_left.mp hd
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc,Finset.insert_union,
      layer_insert K A h (show i ∉ X ∪ U from fun H => (Finset.mem_union.mp H).elim hi h1)]
    have hc : Real.cosh H ≤ Real.cosh (h i) := cosh_mono hH (hh i)
    have hv := layer_good hK A (fun v => hH.trans (hh v)) (X ∪ U)
    exact (mul_le_mul (pow_le_pow_left₀ (Real.cosh_pos _).le hc 2) (ih h2)
      (mul_nonneg (by positivity) (layer_good hK A (fun v => hH.trans (hh v)) U f g hf hg))
      (sq_nonneg _)).trans (lift_ge hv (sign_at i) (hH.trans (hh i)) hf hg)

end
end IsingStability.Stopped.Susc.Free.Light
