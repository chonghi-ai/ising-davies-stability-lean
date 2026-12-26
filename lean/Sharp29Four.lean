import Sharp29Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.FK
noncomputable section
variable {L : Type} [DecidableEq L]

theorem cross_sum {X Y U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hx : X ≤ U) (hy : Y ≤ U) (hp : X*Y ≤ U*V) : X+Y ≤ U+V := by
  rcases hU.eq_or_lt with h|h
  · linarith
  apply le_of_mul_le_mul_left _ h
  nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem compress {a b c d u v s t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₀ : a*c ≤ u*s) (h₁ : b*d ≤ v*t)
    (h₂ : a*d ≤ u*t) (h₃ : b*c ≤ u*t) :
    (a+b)*(c+d) ≤ (u+v)*(s+t) := by
  have hp : a*d*(b*c) ≤ u*t*(v*s) := calc
    _ = b*d*(a*c) := by ring
    _ ≤ v*t*(u*s) := mul_le_mul h₁ h₀ (mul_nonneg ha hc) (mul_nonneg hv ht)
    _ = _ := by ring
  linarith only [h₀,h₁,cross_sum (mul_nonneg hu ht) (mul_nonneg hv hs) h₂ h₃ hp]

/-- Four functions inequality on Boolean intervals. All zero-weight cases are included. -/
theorem four (H : Finset L) (f g u v : Finset L → ℝ)
    (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A) (hu : ∀ A, 0 ≤ u A) (hv : ∀ A, 0 ≤ v A)
    (h : ∀ A ⊆ H, ∀ B ⊆ H, f A * g B ≤ u (A ∩ B) * v (A ∪ B)) :
    (∑ A ∈ H.powerset, f A) * (∑ B ∈ H.powerset, g B) ≤
      (∑ A ∈ H.powerset, u A) * (∑ B ∈ H.powerset, v B) := by
  induction H using Finset.induction_on generalizing f g u v with
  | empty => simpa using h ∅ (by simp) ∅ (by simp)
  | @insert e H he ih =>
    have h' (A : Finset L) (hA : A ⊆ H) (B : Finset L) (hB : B ⊆ H) :
        (f A + f (insert e A))*(g B + g (insert e B)) ≤
        (u (A ∩ B) + u (insert e (A ∩ B))) * (v (A ∪ B) + v (insert e (A ∪ B))) := by
      have ha : A ⊆ insert e H := hA.trans (Finset.subset_insert _ _)
      have hb : B ⊆ insert e H := hB.trans (Finset.subset_insert _ _)
      have hia : insert e A ⊆ insert e H := Finset.insert_subset_insert e hA
      have hib : insert e B ⊆ insert e H := Finset.insert_subset_insert e hB
      apply compress (hf _) (hg _) (hu _) (hu _) (hv _) (hv _) (h A ha B hb)
      · simpa only [← Finset.insert_inter_distrib, ← Finset.insert_union_distrib] using h _ hia _ hib
      · simpa only [Finset.inter_insert_of_notMem (Finset.notMem_mono hA he),Finset.union_insert]
          using h A ha _ hib
      · simpa only [Finset.insert_inter_of_notMem (Finset.notMem_mono hB he),Finset.insert_union]
          using h _ hia B hb
    rw [Finset.sum_powerset_insert he,Finset.sum_powerset_insert he,
        Finset.sum_powerset_insert he,Finset.sum_powerset_insert he]
    simpa only [Finset.sum_add_distrib] using ih
      (fun A => f A + f (insert e A)) (fun A => g A + g (insert e A))
      (fun A => u A + u (insert e A)) (fun A => v A + v (insert e A))
      (fun _ => add_nonneg (hf _) (hf _)) (fun _ => add_nonneg (hg _) (hg _))
      (fun _ => add_nonneg (hu _) (hu _)) (fun _ => add_nonneg (hv _) (hv _)) h'

theorem assoc (H : Finset L) (w f g : Finset L → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hf : ∀ A, 0 ≤ f A) (hg : ∀ A, 0 ≤ g A)
    (mf : Monotone f) (mg : Monotone g)
    (h : ∀ A B, w A * w B ≤ w (A ∩ B) * w (A ∪ B)) :
    (∑ A ∈ H.powerset, f A * w A) * (∑ B ∈ H.powerset, g B * w B) ≤
      (∑ A ∈ H.powerset, w A) * (∑ B ∈ H.powerset, f B * g B * w B) := by
  refine four H _ _ _ _ (fun _ => mul_nonneg (hf _) (hw _))
    (fun _ => mul_nonneg (hg _) (hw _)) hw
    (fun _ => mul_nonneg (mul_nonneg (hf _) (hg _)) (hw _)) ?_
  intro A _ B _
  have hfg : f A*g B ≤ f (A ∪ B)*g (A ∪ B) :=
    mul_le_mul (mf Finset.subset_union_left) (mg Finset.subset_union_right) (hg _) (hf _)
  calc
    _ = (f A*g B)*(w A*w B) := by ring
    _ ≤ (f (A ∪ B)*g (A ∪ B))*(w (A ∩ B)*w (A ∪ B)) :=
      mul_le_mul hfg (h A B) (mul_nonneg (hw _) (hw _)) (mul_nonneg (hf _) (hg _))
    _ = _ := by ring

end
end IsingStability.Stopped.Susc.Free.SL.FK
