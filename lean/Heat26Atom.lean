import Heat26Harris

/-! # A singleton segment determines its physical ring, and all other sites hold -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

open UniformMark
namespace Schedule
variable {S : Schedule d J h β} {ω : Space d} {a b : Span} {X : Span → Bool → Spin (Fin d → ℤ)}

theorem Good.singleton (hg : S.Good ω) (hab : a ≤ b) (i : ClockCube d R)
    (m : ↥(clockBins d J h β))
    (he : S.rings R a b ω.1 = clockAppend _ (clockEmpty _) i m) :
    ∃ τ ∈ Set.Ioc a b, ∃ u, S.points ω {(τ,latticeSite i,u)} ≠ 0 ∧
      bin (clockBins d J h β) (heatThresholds_one _) u = m ∧
      ∀ y ∈ Set.Ioc a b, ∀ (j : ClockCube d R) v, S.points ω {(y,latticeSite j,v)} ≠ 0 →
        y = τ ∧ j = i := by
  let k : RingKey d := (latticeSite i,S.offset R ω.1 a i)
  let τ := S.arrival k ω.1
  let u := S.actualMark ω.1 ω.2 a i m
  have hw : S.timedWord ω R a b = [(i,k,m,u)] := S.actual_entry i m he ω.2
  have hs : S.stream ω R a b = [(τ,latticeSite i,u)] := by rw [stream,hw]; rfl
  obtain ⟨_,hi,hm,hu⟩ := S.timedWord_entry (ω:=ω) hg.1 hab
    (show (i,k,m,u) ∈ S.timedWord ω R a b by rw [hw]; exact List.mem_singleton_self _)
  have hp := (S.stream_mem hg.1 R hab (τ,latticeSite i,u)).mp (by rw [hs]; exact .head _)
  refine ⟨τ,hi,u,hp.1,?_,?_⟩
  · rw [hu,S.clean_key hg,hm]
  intro y hy j v hv
  have ht := (S.stream_mem hg.1 R hab (y,latticeSite j,v)).mpr ⟨hv,hy,j,rfl⟩
  simp only [hs,List.mem_singleton,Prod.mk.injEq] at ht
  exact ⟨ht.1,latticeSite_injective ht.2.1⟩

theorem Good.empty (hg : S.Good ω) (hx : Harris J h β (S.points ω) X)
    (hab : a ≤ b) (hl : (S.timedWord ω R a b).length = 0) (i : ClockCube d R) (c : Bool) :
    X b c (latticeSite i) = X a c (latticeSite i) := by
  refine hx.hold hab _ (fun y hy v => ?_) c
  by_contra hv
  have ht := (S.stream_mem hg.1 R hab (y,latticeSite i,v)).mpr ⟨hv,hy,i,rfl⟩
  rw [stream,List.length_eq_zero_iff.mp hl,List.map_nil] at ht
  exact List.not_mem_nil ht

end Schedule

end ClockGrid
end
end IsingStability.Stopped
