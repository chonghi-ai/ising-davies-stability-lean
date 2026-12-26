import ThinTimeScale

/-! # The least power below the magnetisation and the strict lower bound -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

theorem thin_least_log (m ε : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (he : 0 < ε) (he1 : ε < 1) :
    IsLeast {k : ℕ | 0 < k ∧ ε^k < m} (⌊Real.log m / Real.log ε⌋₊ + 1) := by
  have hneg : Real.log ε < 0 := Real.log_neg he he1
  have hn : 0 ≤ Real.log m / Real.log ε :=
    div_nonneg_of_nonpos (Real.log_nonpos hm.le hm1) hneg.le
  have hiff (k : ℕ) : ε^k < m ↔ ⌊Real.log m / Real.log ε⌋₊ < k := by
    rw [Nat.floor_lt hn, div_lt_iff_of_neg hneg,
      ← Real.log_lt_log_iff (pow_pos he k) hm,Real.log_pow]
  exact ⟨⟨Nat.succ_pos _,(hiff _).mpr (Nat.lt_succ_self _)⟩,
    fun k hk => Nat.succ_le_of_lt ((hiff k).mp hk.2)⟩

theorem thin_least (m ε : ℝ) (hm : 0 < m) (he : 0 < ε) (he1 : ε < 1) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ ε^k < m} k := by
  rcases le_or_gt m 1 with h|h
  · exact ⟨_,thin_least_log m ε hm h he he1⟩
  exact ⟨1,⟨Nat.one_pos,by simpa only [pow_one] using he1.trans h⟩, fun _ hk => hk.1⟩

/-- The submultiplicativity iteration starts at the first positive power.
No assumption D(0) ≤ 1 is available for unhalved trace distance. -/
theorem thin_iterate (D : ℝ → ℝ) (hu : ∀ s t, 0 ≤ s → 0 ≤ t → D (s+t) ≤ D s * D t)
    (t ε : ℝ) (ht : 0 ≤ t) (hn : 0 ≤ D t) (hh : D t ≤ ε) (k : ℕ) (hk : 0 < k) :
    D (t * (k:ℝ)) ≤ ε^k := by
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k ih =>
    rcases k.eq_zero_or_pos with he | he
    · subst k
      simpa using hh
    rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
    exact (hu _ _ (by positivity) ht).trans
      (mul_le_mul (ih he) hh hn (pow_nonneg (hn.trans hh) k))

theorem thin_hit_strict (D : ℝ → ℝ) (hmono : AntitoneOn D (Set.Ici 0))
    (hu : ∀ s t, 0 ≤ s → 0 ≤ t → D (s+t) ≤ D s * D t)
    (t T m ε : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T) (hn : 0 ≤ D t) (hh : D t ≤ ε)
    (hlow : m ≤ D T) (k : ℕ) (hk : 0 < k) (hk' : ε^k < m) : T / k < t := by
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < k)).mpr
  apply lt_of_not_ge
  intro h
  exact ((thin_iterate D hu t ε ht hn hh k hk).trans_lt hk').not_ge
    (hlow.trans (hmono (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr hT) h))

end
end IsingStability.Stopped
