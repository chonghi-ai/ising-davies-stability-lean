import RefreshCell
import EventRead
import ClockPathLaw
import Mathlib.Probability.ProductMeasure

/-! # An independent uniform tape indexed by lattice site and occurrence -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockGrid ClockPast
variable {d R n : ℕ} {J h β : ℝ}

abbrev Tape (d : ℕ) := RingKey d → Mark
abbrev Space (d : ℕ) := Seed × Tape d

def noise (d : ℕ) : Measure (Tape d) :=
  Measure.infinitePi (fun _ : RingKey d => unitLaw)

def common (d : ℕ) : Measure (Space d) := seedLaw.prod (noise d)

instance noise_prob (d : ℕ) : IsProbabilityMeasure (noise d) := by
  unfold noise
  infer_instance

instance common_prob (d : ℕ) : IsProbabilityMeasure (common d) := by
  unfold common
  infer_instance

theorem common_rectangle (E : Set Seed) (F : Set (Tape d)) :
    common d (E ×ˢ F) = seedLaw E * noise d F := Measure.prod_prod _ _

theorem common_first (E : Set Seed) :
    common d {ω | ω.1 ∈ E} = seedLaw E := by
  have he : {ω : Space d | ω.1 ∈ E} = E ×ˢ Set.univ := by ext; simp
  rw [he,common_rectangle,measure_univ,mul_one]

theorem common_ae {P : Seed → Prop} (hP : ∀ᵐ t ∂seedLaw, P t) :
    ∀ᵐ ω ∂common d, P ω.1 := by
  rw [ae_iff] at hP ⊢
  exact (common_first {t | ¬P t}).trans hP

theorem noise_box {I : Type} [Fintype I] (f : I ↪ RingKey d)
    (E : I → Set Mark) (hE : ∀ i, MeasurableSet (E i)) :
    noise d {v | ∀ i, v (f i) ∈ E i} = ∏ i, unitLaw (E i) := by
  classical
  let D := Function.extend f E (fun _ => Set.univ)
  have he (i : I) : D (f i) = E i := f.injective.extend_apply _ _ _
  have hm (k) (hk : k ∈ Finset.univ.map f) : MeasurableSet (D k) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    rw [he]
    exact hE i
  have hx : {v : Tape d | ∀ i, v (f i) ∈ E i} =
      (↑(Finset.univ.map f) : Set (RingKey d)).pi D := by
    ext v
    constructor
    · intro hv k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
      rw [he]
      exact hv i
    · intro hv i
      rw [← he i]
      exact hv _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [hx,noise,Measure.infinitePi_pi _ hm,Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => congrArg unitLaw (he i)

variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

def sampler (v : Tape d) (k : RingKey d) (m : ↥s) := redraw s hs m (v k)

theorem raw_marks_measurable (u : Fin n → ClockCube d R) (m : Fin n → ↥s) :
    Measurable (fun v => readMarks (sampler s hs v) u m) :=
  by
    apply Measurable.of_eval
    intro i
    exact (redraw_measurable s hs (m i)).comp
      (show Measurable (fun v : Tape d => v (ringKey u i)) from measurable_pi_apply _)

theorem noise_marked (u : Fin n → ClockCube d R) (m : Fin n → ↥s) (E : Fin n → Set Mark)
    (hE : ∀ i, MeasurableSet (E i)) :
    noise d {v | readMarks (sampler s hs v) u m ∈ Set.univ.pi E} =
      ∏ i, unitLaw (redraw s hs (m i) ⁻¹' E i) := by
  simpa only [Set.mem_pi, Set.mem_univ,forall_true_left,readMarks,sampler,Set.mem_preimage] using
    noise_box (ringKey u) _ (fun i => redraw_measurable s hs (m i) (hE i))

include h1 in
theorem mix_cells (E : Fin n → Set Mark) (hE : ∀ i, MeasurableSet (E i)) :
    (∑ m : Fin n → ↥s, ENNReal.ofReal (cellProduct s m) *
      ∏ i, unitLaw (redraw s hs (m i) ⁻¹' E i)) = ∏ i, unitLaw (E i) := by
  classical
  have hw (i) := by_values unitLaw (E i) (hE i) (bin s h1) (bin_measurable s h1)
  conv_rhs => arg 2; ext i; rw [hw i]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [cellProduct, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    Midpoint.mass_nonneg s (hs _ (m i).property).1),← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => redraw_volume s h1 hs (m i) (E i)

end UniformMark
end
end IsingStability.Stopped


