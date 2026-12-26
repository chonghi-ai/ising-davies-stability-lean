import Rate28Colors

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L : ℕ} {S U : TorusSite d L → Prop} {f g : Obs d L} {i : TorusSite d L}

def Local (S : TorusSite d L → Prop) (f : Obs d L) :=
  ∀ x y, (∀ k, S k → x k = y k) → f x = f y

def near (o : TorusSite d L) (n : ℕ) (k : TorusSite d L) := torusDepth o k ≤ n

def band (o : TorusSite d L) (n c : ℕ) (k : TorusSite d L) :=
  near o n k ∨ (near o (n+1) k ∧ shade k ≠ c)

theorem Local.mono (hf : Local S f) (he : ∀ k, S k → U k) :
    Local U f := fun x y h => hf x y fun k hk => h k (he k hk)

theorem Local.smul_sub (hf : Local S f) (hg : Local S g) (a : ℝ) :
    Local S (a • f - g) := by
  intro x y he
  simp only [Pi.sub_apply, Pi.smul_apply, hf x y he, hg x y he]

theorem local_obs (hi : S i) : Local S (obs i) :=
  fun _ _ h => congrArg spinSign (h i hi)

theorem near_obs (i : TorusSite d L) : Local (near i 0) (obs i) :=
  local_obs (by simp [near,torusDepth,coordDist,coordGap])

variable (J β : ℝ)

theorem fixed_of_local (hf : Local S f) (hi : ¬S i) : P J β i f = f := by
  funext x
  have he : f (fullFlip i x) = f x := by
    apply hf
    intro k hk
    have hne : k ≠ i := by rintro rfl; exact hi hk
    exact Function.update_of_ne hne _ _
  simp [P,he]

theorem local_update (hf : Local S f) (hi : ∀ k ∈ closedNbr i, S k) :
    Local S (P J β i f) := by
  intro x y he
  have hxy := fun k hk => he k (hi k hk)
  have hu : f (fullFlip i x) = f (fullFlip i y) := by
    apply hf
    intro k hk
    by_cases h : k = i
    · subst k
      simp [fullFlip, he i hk]
    · simp [fullFlip,h,he k hk]
  simp only [P, torusLoss_local J 0 i x y hxy, hf x y he, hu]

theorem band_update (hl : 3 ≤ L) {o : TorusSite d L} {n c : ℕ}
    (hi : shade i = c) (hf : Local (band o n c) f) :
    Local (band o n c) (P J β i f) := by
  by_cases hin : near o n i
  · apply local_update J β hf
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | he
    · exact Or.inl hin
    · exact Or.inr ⟨(torusDepth_step o i k he).trans (Nat.succ_le_succ hin),
        hi ▸ (shade_ne hl he).symm⟩
  · rw [fixed_of_local J β hf (show ¬band o n c i by simp [band,hin,hi])]
    exact hf

theorem ip_obs (i j : TorusSite d L) : ip J β (obs i) (obs j) = corr J β i j := by
  simp only [ip,obs,corr,mul_assoc]

theorem obs_unit (i : TorusSite d L) : ip J β (obs i) (obs i) = 1 :=
  (ip_obs J β i i).trans (corr_self J β i)

theorem obs_centered (i : TorusSite d L) : Centered J β (obs i) := by
  have he := Equiv.sum_comp (invert d L) (fun x => gibbsProb J 0 β x * spinSign (x i))
  simp only [Centered,obs,invert_gibbs,invert_sign,mul_neg,Finset.sum_neg_distrib] at he ⊢
  linarith

end
end IsingStability.Stopped.Susc.Rate
