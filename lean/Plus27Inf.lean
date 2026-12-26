import Plus27Right

/-! # An extended critical inverse temperature including the empty ordered phase -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.SL

variable {d : ℕ} {J β βc : ℝ}

def criticalBeta (d : ℕ) (J : ℝ) : ENNReal :=
  sInf (ENNReal.ofReal '' orderedSet d J)

theorem criticalBeta_top : criticalBeta d J = ⊤ ↔ orderedSet d J = ∅ := by
  constructor
  · intro he
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have h : criticalBeta d J ≤ ENNReal.ofReal b := sInf_le (Set.mem_image_of_mem _ hb)
    exact ENNReal.ofReal_lt_top.not_ge (he ▸ h)
  intro he
  simp [criticalBeta,he]

theorem criticalBeta_glb (ht : criticalBeta d J ≠ ⊤) :
    IsGLB (orderedSet d J) (criticalBeta d J).toReal := by
  constructor
  · intro b hb
    exact (ENNReal.le_ofReal_iff_toReal_le ht hb.1).mp (sInf_le (Set.mem_image_of_mem _ hb))
  intro t ht'
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal ht]
  apply le_sInf
  rintro _ ⟨b,hb,rfl⟩
  exact ENNReal.ofReal_le_ofReal (ht' hb)

theorem glb_eq (hc : IsGLB (orderedSet d J) βc) :
    criticalBeta d J = ENNReal.ofReal βc := by
  have hn : criticalBeta d J ≠ ⊤ := mt criticalBeta_top.mp hc.nonempty.ne_empty
  rw [hc.unique (criticalBeta_glb hn), ENNReal.ofReal_toReal hn]

theorem finite_critical (hJ : 0 ≤ J) (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (ht : criticalBeta d J ≠ ⊤) : Critical d J (criticalBeta d J).toReal :=
  glb_critical hJ (criticalBeta_glb ht) hf

theorem excluded_glb (hb : 0 ≤ β) (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    IsGLB (orderedSet d J) (criticalBeta d J).toReal ∧ (criticalBeta d J).toReal ≤ β := by
  have hn := (he.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨criticalBeta_glb hn,(ENNReal.le_ofReal_iff_toReal_le hn hb).mp he⟩

theorem excluded_static (hJ : 0 ≤ J) (hb : 0 ≤ β) (hf : ∀ b : ℝ, 0 ≤ b → Cut d J b)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) : StaticInput d J β :=
  have hh := excluded_glb hb he
  critical_static hJ ENNReal.toReal_nonneg hh.2 (glb_critical hJ hh.1 hf)

end Susc.Free.SL
end
end IsingStability.Stopped
