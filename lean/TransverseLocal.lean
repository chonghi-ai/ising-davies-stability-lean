import SiteGKLS
import TraceDual
import SiteNorm
import Mathlib.Tactic.Module
import CommonSite
import InteriorSite
import CoreTensor
import GraphDavies
import PhysicalSplit
import SinglePositive
import StoppedMarginals
import Lemma45
import StoppedPositive
import TorusSpeedMass
import StoppedTrace
import TorusDavies
import DaviesSupport
import SiteLocality
import DaviesBasis
import SiteCovariance
import OddSite
import ObservableNorm
import TorusDefect
import Lemma33
import DephasingComm
import DephasingLoad
import DephasingIncrement
import DephasingSite
import DephasingTotal
import Lemma34
import ExitApplications
import IntegratedTelescope
import CenterTrace
import TorusTrace
import CutPinch
import Lemma42
import CenterOscillation
import TorusOscillation
import GlobalCut
import ChartStop
import TorusCutBound
import Lemma41
import CutPropagation
import StoppedComparison
import ZPinch
import Lemma36
import SwitchSource
import SwitchEstimate
import Proposition35
import OneStep
import OneStepHalf
import OneStepV2
import InfluenceTorus
import DiagonalStrict
import FullPinch
import TorusGibbs
import FixedPerturb
import FixedVolume

/-! ## BathAction -/
/-! # A transverse bath with normalized nonnegative weights -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

class Bath (a : outParam ℝ) where
  p : ℝ
  value : p = a
  lo : 0 ≤ p
  hi : p ≤ 1

variable {a : ℝ} [b : Bath a]

def weight : ℝ := 2 * min b.p (1 - b.p)

theorem weight_nonneg : 0 ≤ weight :=
  mul_nonneg (by norm_num) (le_min b.lo (sub_nonneg.mpr b.hi))

theorem weight_le_one : weight ≤ 1 := by
  unfold weight
  linarith only [min_le_left b.p (1-b.p), min_le_right b.p (1-b.p)]

def Active (κ : ℝ) : Prop := 0 ≤ κ ∧ (0 < κ ∨ 0 < weight)

def siteOp {A : Type} [Fintype A] (f : A ≃ A) (spin : A → Bool)
    (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ) : Block A →ₗ[ℝ] Block A where
  toFun M := Matrix.of fun i j =>
    (if ω (f i) = ω (f j) then (if spin (f i) = spin (f j) then 1 else 2*b.p-1 : ℝ) • r (ω (f i)) • M (f i) (f j) else 0) -
      ((r (ω i) + r (ω j)) / 2) • M i j -
      (if spin i = spin j then 0 else 2 * κ : ℝ) • M i j
  map_add' M N := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, smul_add]
    split <;> abel
  map_smul' a M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_sub]
    split <;> simp only [smul_zero, smul_comm a]

variable {A : Type} [Fintype A] (f : A ≃ A) (spin : A → Bool)
    (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)

theorem siteOp_apply (M : Block A) (i j : A) :
    siteOp f spin ω r κ M i j =
      (if ω (f i) = ω (f j) then (if spin (f i) = spin (f j) then 1 else 2*b.p-1 : ℝ) • r (ω (f i)) • M (f i) (f j) else 0) -
      ((r (ω i) + r (ω j)) / 2) • M i j -
      (if spin i = spin j then 0 else 2 * κ : ℝ) • M i j := rfl

theorem siteOp_trace (M : Block A) : matrixTrace A (siteOp f spin ω r κ M) = 0 := by
  simp only [matrixTrace_apply, siteOp_apply, ↓reduceIte, one_smul, add_self_div_two,
    zero_smul, sub_zero, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (f.sum_comp (fun i => r (ω i) • M i i))

end
end IsingStability.Stopped.Weighted

/-! ## BathDual -/
/-! # Weighted gains, trace duality, and the two pinching operations -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {p₀ : ℝ} [b : Bath p₀] {A : Type} [Fintype A] [DecidableEq A]
    (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)

def pauliGain (O : Block A) : Block A :=
  Matrix.of fun i j => if ω i = ω j then
    (if spin i = spin j then 1 else 2*b.p-1 : ℝ) • r (ω i) • O (f i) (f j) else 0

def heisenbergSite (O : Block A) : Block A :=
  let C : Block A := Matrix.diagonal (fun i => (r (ω i) : ℂ))
  pauliGain f spin ω r O - (1 / 2 : ℝ) • (C * O + O * C) +
    κ • (pauliZ spin * O * pauliZ spin - O)

theorem heisenbergSite_apply (O : Block A) (i j : A) :
    heisenbergSite f spin ω r κ O i j =
      (if ω i = ω j then (if spin i = spin j then 1 else 2*b.p-1 : ℝ) • r (ω i) • O (f i) (f j) else 0) -
      ((r (ω i) + r (ω j)) / 2) • O i j -
      (if spin i = spin j then 0 else 2 * κ : ℝ) • O i j := by
  unfold heisenbergSite
  rw [Matrix.add_apply, Matrix.sub_apply, pauliZ_term, pauliGain, Matrix.of_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

omit [DecidableEq A] in
include hf in
theorem siteGain_trace_dual (M O : Block A) :
    (∑ i, ∑ j, (if ω (f i) = ω (f j)
      then (if spin (f i) = spin (f j) then 1 else 2*b.p-1 : ℝ) • r (ω (f i)) • M (f i) (f j) else 0) * O j i) =
    ∑ i, ∑ j, M i j * (if ω j = ω i
      then (if spin j = spin i then 1 else 2*b.p-1 : ℝ) • r (ω j) • O (f j) (f i) else 0) := by
  refine Fintype.sum_equiv f _ _ (fun i => ?_)
  refine Fintype.sum_equiv f _ _ (fun j => ?_)
  simp only [hf j, hf i, eq_comm (a := spin (f j)), eq_comm (a := ω (f j))]
  split
  · next he => simp only [he, smul_mul_assoc, mul_smul_comm]
  · simp only [mul_zero, zero_mul]

include hf in
/-- Ordinary trace pairing on arbitrary complex matrices, without a Hermiticity restriction. -/
theorem siteOp_trace_dual (M O : Block A) :
    matrixTrace A (siteOp f spin ω r κ M * O) = matrixTrace A (M * heisenbergSite f spin ω r κ O) := by
  simp only [matrixTrace_apply, Matrix.mul_apply, siteOp_apply, heisenbergSite_apply f spin ω r κ,
    sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [siteGain_trace_dual f spin ω r hf]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [add_comm (r (ω i)), smul_mul_assoc, mul_smul_comm]
  · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [eq_comm (a := spin i), smul_mul_assoc, mul_smul_comm]

theorem observableDual_site (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (_hs : ∀ i, spin (f i) = !spin i) (O : Block A) :
    observableDual (siteOp f spin ω r κ) O = heisenbergSite f spin ω r κ O := by
  apply Matrix.ext
  intro i j
  rw [observableDual_apply, siteOp_trace_dual f spin ω r κ hf, matrixTrace_single_mul]
end
end IsingStability.Stopped.Weighted

/-! ## BathJumpsBranch -/
/-! # One transverse branch and the balanced jump identity -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

def branch (U : Block A) (ω : A → ℝ) (r : ℝ → ℝ) : Block A →ₗ[ℝ] Block A :=
  ∑ w ∈ Finset.univ.image ω, r w • dissipator (U * freqProj ω w)

theorem branch_gkls (U : Block A) (ω : A → ℝ) (r : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) : IsGKLS (branch U ω r) :=
  .sum _ _ (fun w _ => .scale (hr w) (.jump _))

variable (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)

include hf hs in
theorem balanced_branch :
    IsingStability.Stopped.siteOp f spin ω r 0 =
      (1/2 : ℝ) • (branch (pauliX f) ω r + branch (pauliY f spin) ω r) := by
  rw [siteOp_jump_representation _ _ _ _ _ hf hs,zero_smul,add_zero,
    branch,branch,← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← smul_add,smul_smul,one_div,inv_mul_eq_div]

include hf in
theorem branch_X_apply (M : Block A) (i j : A) :
    branch (pauliX f) ω r M i j =
      (if ω (f i) = ω (f j) then r (ω (f i)) • M (f i) (f j) else 0)
      - ((r (ω i) + r (ω j)) / 2) • M i j := by
  simp only [branch,LinearMap.sum_apply,LinearMap.smul_apply,
    projected_jump _ _ _ (pauliX_symmetry f hf) (freqProj_projection ω _),
    smul_sub,Finset.sum_sub_distrib,Matrix.sub_apply,smul_smul,mul_one_div,
    transverse_loss_entry]
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (ω (f i))
    (Finset.mem_image_of_mem ω (Finset.mem_univ (f i)))]
  · by_cases h : ω (f i) = ω (f j) <;>
      simp [pauliX,rowFlip_sandwich f hf,freqProj,h,eq_comm (a := ω (f j))]
  · intro w _ hw
    simp [pauliX,rowFlip_sandwich f hf,freqProj,Ne.symm hw]

end
end IsingStability.Stopped.Weighted

/-! ## BathJumps -/
/-! # Unequal bath weights and their positive single-branch remainder -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]
variable {a : ℝ} [b : Bath a]
variable (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)

include hf hs in
theorem siteOp_jumps :
    siteOp f spin ω r κ = b.p • branch (pauliX f) ω r +
      (1-b.p) • branch (pauliY f spin) ω r + κ • dissipator (pauliZ spin) := by
  have hmul :
      b.p • branch (pauliX f) ω r + (1-b.p) • branch (pauliY f spin) ω r =
      (2*b.p-1) • branch (pauliX f) ω r +
        (2*(1-b.p)) • IsingStability.Stopped.siteOp f spin ω r 0 := by
    rw [balanced_branch _ _ _ _ hf hs]
    module
  rw [hmul]
  apply LinearMap.ext
  intro M
  apply Matrix.ext
  intro i j
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Matrix.add_apply,dissipator_Z,pauliZ_term]
  simp only [Matrix.smul_apply,siteOp_apply,branch_X_apply _ _ _ hf,
    IsingStability.Stopped.siteOp_apply]
  by_cases h : spin (f i) = spin (f j) <;> by_cases h' : ω (f i) = ω (f j) <;>
    simp only [h,h',↓reduceIte,and_true,and_false,
      mul_zero,ite_self,zero_smul,one_smul] <;> module

omit [DecidableEq A] in
include hf hs in
theorem siteOp_gkls (hr : ∀ w, 0 ≤ r w) (hk : 0 ≤ κ) : IsGKLS (siteOp f spin ω r κ) := by
  classical
  rw [siteOp_jumps _ _ _ _ _ hf hs]
  exact .add (.add (.scale b.lo (branch_gkls _ _ _ hr))
    (.scale (sub_nonneg.mpr b.hi) (branch_gkls _ _ _ hr))) (.scale hk (.jump _))

def residue : Block A →ₗ[ℝ] Block A :=
  (b.p - min b.p (1-b.p)) • branch (pauliX f) ω r +
    (1 - b.p - min b.p (1-b.p)) • branch (pauliY f spin) ω r

theorem residue_branch :
    residue f spin ω r = (1-weight) •
      branch (if b.p ≤ 1-b.p then pauliY f spin else pauliX f) ω r := by
  unfold residue weight
  split
  · next h =>
    rw [min_eq_left h,sub_self,zero_smul,zero_add]
    module
  · next h =>
    rw [min_eq_right (le_of_not_ge h),sub_self,zero_smul,add_zero]
    module

theorem residue_gkls (_hf : Function.Involutive f) (_hs : ∀ i, spin (f i) = !spin i)
    (hr : ∀ w, 0 ≤ r w) : IsGKLS (residue f spin ω r) := by
  rw [residue_branch]
  exact .scale (sub_nonneg.mpr weight_le_one) (branch_gkls _ _ _ hr)

include hf hs in
theorem siteOp_split :
    siteOp f spin ω r κ =
      weight • IsingStability.Stopped.siteOp f spin ω r 0 +
      residue f spin ω r + κ • dissipator (pauliZ spin) := by
  rw [siteOp_jumps _ _ _ _ _ hf hs,balanced_branch _ _ _ _ hf hs,residue,weight]
  module

end
end IsingStability.Stopped.Weighted

/-! ## BathBlock -/
/-! # Unequal transverse weights

The following results specialize the argument of CommonSite, InteriorSite, CoreTensor, GraphDavies
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- CommonSite -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {S W : Type}

variable [Fintype S] [DecidableEq S] [Fintype W]

theorem siteOp_z (f : (Spin S × W) ≃ (Spin S × W)) (spin : Spin S × W → Bool)
    (ω : Spin S × W → ℝ) (r : ℝ → ℝ) (κ : ℝ) (l : S)
    (hf : ∀ i j, (f i).1 l = (f j).1 l ↔ i.1 l = j.1 l) (M : Block (Spin S × W)) :
    siteOp f spin ω r κ (zConj l M) = zConj l (siteOp f spin ω r κ M) := by
  ext i j
  simp only [siteOp_apply, zConj_apply, hf i j]
  by_cases h : i.1 l = j.1 l
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, smul_neg]
    split <;> abel

end
end IsingStability.Stopped.Weighted

/- InteriorSite -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section
open scoped Classical

variable {A C S W : Type}

section Local
variable [Fintype A] [DecidableEq A] [Fintype W]

def insideOp (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ) :
    Block (A × W) →ₗ[ℝ] Block (A × W) :=
  siteOp (f.prodCongr (Equiv.refl W)) (fun z => spin z.1) (fun z => ω z.1) r κ

theorem inside_blocks (f : A ≃ A) (spin : A → Bool) (ω : A → ℝ) (r : ℝ → ℝ)
    (κ : ℝ) (y : A → Block W) :
    insideOp f spin ω r κ (packBlocks y) =
      packBlocks (fun x => r (ω (f x)) • y (f x) - r (ω x) • y x) := by
  apply Matrix.ext
  rintro ⟨x,u⟩ ⟨z,v⟩
  by_cases h : x = z
  · subst z
    simp [insideOp, siteOp_apply, packBlocks_apply, add_self_div_two]
  · have hf : f x ≠ f z := fun eq => h (f.injective eq)
    simp [insideOp, siteOp_apply, packBlocks_apply, h, hf]

theorem inside_flip (f : A ≃ A) (hf : Function.Involutive f) (spin : A → Bool)
    (ω : A → ℝ) (r : ℝ → ℝ) (κ : ℝ) (x : A) (v : Block W) :
    insideOp f spin ω r κ (packBlocks (atom x v)) =
      packBlocks (r (ω x) • (atom (f x) v - atom x v)) := by
  rw [inside_blocks]
  congr 1
  funext z
  have he : x = f z ↔ f x = z := by
    constructor
    · rintro rfl
      exact hf z
    · rintro rfl
      exact (hf x).symm
  simp only [Pi.smul_apply, Pi.sub_apply, smul_sub, atom_apply]
  congr 1
  · by_cases h : x = f z
    · rw [ite_eq_left h, ite_eq_left (he.mp h), h]
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h), smul_zero, smul_zero]
  · by_cases h : x = z
    · subst z
      rfl
    · simp [h]

end Local

variable [DecidableEq C] [DecidableEq S]

variable [Fintype C] [Fintype S] [Fintype W]

def interiorSite (i : C ⊕ S) (m : Label C S → ℝ) (β κ : ℝ) :
    Block (Label C S × W) →ₗ[ℝ] Block (Label C S × W) :=
  insideOp (flipAt i) (bit i) (fun x => isingLoss (bit i x) (m x)) (isingRate β) κ

theorem interior_updates (i : C ⊕ S) (m : Label C S → ℝ) (β κ : ℝ)
    (x : Label C S) (v : Block W) :
    interiorSite i m β κ (packBlocks (atom x v)) =
      packBlocks (weigh (isingProb β (m x)) (fun a => atom (writeSpin i x a) v) - atom x v) := by
  rw [interiorSite, inside_flip _ (flipAt_involutive i), flip_to_write]

end
end IsingStability.Stopped.Weighted

/- CoreTensor -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {C S W : Type}

section Sites
variable [Fintype S] [DecidableEq S] [Fintype W]

theorem coreTensor_site (C : Type) [Fintype C] [DecidableEq C]
    (f : (Spin S × W) ≃ (Spin S × W)) (spin : Spin S × W → Bool) (ω : Spin S × W → ℝ)
    (r : ℝ → ℝ) (κ : ℝ) :
    coreTensor (C := C) (siteOp f spin ω r κ) =
      siteOp (outsideFlip f) (fun x => spin (sharedPart x)) (fun x => ω (sharedPart x)) r κ := by
  ext M i j
  rfl

end Sites

variable [Fintype C] [Fintype S]

end
end IsingStability.Stopped.Weighted

/- GraphDavies -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {C S E : Type}

variable [DecidableEq C] [DecidableEq S] [DecidableEq E]

variable [Fintype C] [Fintype S] [Fintype E]
  (g : ShellGraph C S E) (J h β κ : ℝ)

def physicalSite (i : Vertex C S E) : Block (Basis3 C S E) →ₗ[ℝ] Block (Basis3 C S E) :=
  siteOp (physicalFlip i) (fun x => chart3 C S E x i) (physicalLoss g J h i) (isingRate β) κ

theorem physical_inner (i : Inner g) :
    physicalSite g J h β κ (.inl i.val) =
      interiorSite (W := Spin E) i.val (ballField g J h i) β κ := by
  have hw : physicalLoss g J h (.inl i.val) =
      fun x => isingLoss (bit i.val x.1) (ballField g J h i x.1) := by
    funext x
    rw [physicalLoss_field, chart_inside, inner_field_eq]
  rw [physicalSite, hw]
  rfl

theorem interior_updates_graph (i : Inner g) (x : Label C S) (v : Block (Spin E)) :
    physicalSite g J h β κ (.inl i.val) (packBlocks (atom x v)) =
      packBlocks (weigh (pBall g J h β i x) (fun a => atom (writeSpin i.val x a) v) - atom x v) := by
  rw [physical_inner, interior_updates]
  rfl

def outerSite (o : Outer g) : Block (Label S E) →ₗ[ℝ] Block (Label S E) :=
  siteOp (flipAt o.val) (bit o.val)
    (fun x => isingLoss (bit o.val x) (outerField g J h o x)) (isingRate β) κ

theorem physical_outer (o : Outer g) :
    physicalSite g J h β κ (away C o.val) = coreTensor (outerSite g J h β κ o) := by
  have hw : physicalLoss g J h (away C o.val) =
      fun x => isingLoss (bit o.val (sharedPart x)) (outerField g J h o (sharedPart x)) := by
    funext x
    rw [physicalLoss_field, chart_outside, outer_field_eq]
  rw [outerSite, coreTensor_site, physicalSite, physicalFlip_away, hw]
  simp only [chart_outside]

end
end IsingStability.Stopped.Weighted

/-! ## BathCut -/
/-! # Unequal transverse weights

The following results specialize the argument of PhysicalSplit, SinglePositive
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- PhysicalSplit -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

def fullCommon : EndBlock (Basis3 C S E) :=
  (∑ o : Outer g, physicalSite g J h β κ (away C o.val)) + coreTensor (onExterior K)

def commonOp : EndBlock (Label S E) :=
  (∑ o, outerSite g J h β κ o) + onExterior K

def cutGen : EndBlock (Basis3 C S E) :=
  (∑ i, physicalSite g J h β κ i) + coreTensor (onExterior K)

def commonD := restrictedGen (commonOp g J h β κ K)
def singleL := restrictedGen (cutGen g J h β κ K)

theorem fullCommon_eq :
    fullCommon g J h β κ K = coreTensor (commonOp g J h β κ K) := by
  simp only [fullCommon, commonOp, physical_outer, coreTensor_add, coreTensor_sum]

theorem cut_decomp : cutGen g J h β κ K =
    coreTensor (commonOp g J h β κ K) +
      ∑ i : Inner g, physicalSite g J h β κ (.inl i.val) := by
  rw [cutGen, shell_sum g, ← fullCommon_eq, fullCommon]
  abel

omit [DecidableEq C] [Fintype C] in
theorem common_z (l : S) (M : Block (Label S E)) :
    commonOp g J h β κ K (zConj l M) = zConj l (commonOp g J h β κ K M) := by
  simp only [commonOp, LinearMap.add_apply, sum_at, map_add, map_sum, exterior_z]
  congr 1
  exact Finset.sum_congr rfl fun o _ =>
    siteOp_z _ _ _ _ _ l (flip_shared_agree o.val l) M

omit [DecidableEq C] [Fintype C] in
theorem common_invariant (y : Spin S → Block (Spin E)) :
    commonOp g J h β κ K (packBlocks y) = packBlocks (commonD g J h β κ K y) :=
  zInvariant_pack _ (common_z g J h β κ K) y

omit [DecidableEq C] [Fintype C] in
theorem common_gkls (hk : 0 ≤ κ) (hK : IsGKLS K) : IsGKLS (commonOp g J h β κ K) := by
  apply IsGKLS.add _ (exterior_gkls S hK)
  apply IsGKLS.sum
  intro o _
  exact siteOp_gkls _ _ _ _ _ (flipAt_involutive o.val)
    (fun x => bit_write o.val x (!(bit o.val x))) (fun w => (isingRate_pos β w).le) hk

omit [DecidableEq C] [Fintype C] in
theorem common_trace (hk : 0 ≤ κ) (hK : IsGKLS K) (z : Spin S → Block (Spin E)) :
    ∑ s, matrixTrace (Spin E) (commonD g J h β κ K z s) = 0 := by
  rw [commonD, restrictedGen_apply, read_trace]
  exact (common_gkls g J h β κ K hk hK).trace _

theorem common_on_ball (y : Label C S → Block (Spin E)) :
    fullCommon g J h β κ K (packBlocks y) =
      packBlocks (liftCore (Spin C) (commonD g J h β κ K) y) := by
  rw [fullCommon_eq]
  exact coreTensor_pack _ (common_invariant g J h β κ K) _

theorem cut_column (x : Label C S) (v : Block (Spin E)) :
    cutGen g J h β κ K (packBlocks (atom x v)) =
      packBlocks (liftCore (Spin C) (commonD g J h β κ K) (atom x v) +
        ∑ i : Inner g, (weigh (pBall g J h β i x) (fun a => atom (writeSpin i.val x a) v)
          - atom x v)) := by
  rw [cut_decomp, ← fullCommon_eq, LinearMap.add_apply, common_on_ball, sum_at]
  simp only [map_add, map_sum, map_sub, interior_updates_graph]

theorem physical_split :
    InteriorSplit (fun i : Inner g => i.val) (pBall g J h β) (commonD g J h β κ K)
      (singleL g J h β κ K) := by
  intro x v
  rw [singleL, restrictedGen_apply, cut_column, read_pack]

theorem cut_invariant (y : Label C S → Block (Spin E)) :
    cutGen g J h β κ K (packBlocks y) = packBlocks (singleL g J h β κ K y) := by
  rw [← sum_atom y]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cut_column, physical_split g J h β κ K i (y i)]

theorem physical_marginals (hk : 0 ≤ κ) (hK : IsGKLS K)
    (y : Good (Spin C) (Spin S) → Block (Spin E)) :
    let L := singleL g J h β κ K
    let D := commonD g J h β κ K
    let put := fun i : Inner g => writeSpin i.val
    let Q := jointGen (pBall g J h β) put D
    let out := exitMap (pBall g J h β) put D
    L (goodLeft (Spin C) (Spin S) (Block (Spin E)) y) = push Prod.fst (Q y) ∧
    L (goodRight (Spin C) (Spin S) (Block (Spin E)) y) = push Prod.snd (Q y) ∧
    (∑ x, matrixTrace (Spin E) (Q y x)) = 0 ∧
    ((∀ u, psd (y u)) → ∀ e, psd (out y e)) :=
  coupled_marginal_identities _ _ _ _ (pBall_mem g J h β)
    (physical_split g J h β κ K) (common_trace g J h β κ K hk hK) y

end
end IsingStability.Stopped.Weighted

/- SinglePositive -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

theorem physicalSite_gkls (hk : 0 ≤ κ) (i : Vertex C S E) :
    IsGKLS (physicalSite g J h β κ i) := by
  unfold physicalSite
  apply siteOp_gkls _ _ _ _ _ (physicalFlip_involutive i) _ (fun w => (isingRate_pos β w).le) hk
  intro x
  rw [physicalFlip_chart, Function.update_self]

theorem cutGen_gkls (hk : 0 ≤ κ) (hK : IsGKLS K) :
    IsGKLS (cutGen g J h β κ K) := by
  rw [cutGen, coreTensor_onExterior]
  exact .add (IsGKLS.sum _ _ (fun i _ => physicalSite_gkls g J h β κ hk i))
    (hK.ampGen (Label C S))

theorem singleFlow_pos (hk : 0 ≤ κ) (hK : IsGKLS K) (t : ℝ) (ht : 0 ≤ t)
    (y : Label C S → Block (Spin E)) (hy : ∀ i, psd (y i)) (i : Label C S) :
    psd (blockFlow (singleL g J h β κ K) t y i) := by
  rw [singleL, blockFlow_eq_restrictedFlow _ (cut_invariant g J h β κ K) t ht y]
  exact restrictedFlow_pos _ (cutGen_gkls g J h β κ K hk hK).flow_pos t ht y hy i

theorem singleFlow_trace (hk : 0 ≤ κ) (hK : IsGKLS K) (t : ℝ) (ht : 0 ≤ t)
    (y : Label C S → Block (Spin E)) :
    (∑ i, matrixTrace _ (blockFlow (singleL g J h β κ K) t y i)) =
      ∑ i, matrixTrace _ (y i) := by
  rw [singleL, blockFlow_eq_restrictedFlow _ (cut_invariant g J h β κ K) t ht y]
  exact restrictedFlow_trace _ (fullExp_trace _ _ (canonical_fullExp _)
    (cutGen_gkls g J h β κ K hk hK).trace) t ht y

end
end IsingStability.Stopped.Weighted

/-! ## BathExit -/
/-! # Unequal transverse weights

The following results specialize the argument of StoppedMarginals, Lemma45, StoppedPositive, TorusSpeedMass, StoppedTrace
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- StoppedMarginals -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

section Marginals
variable {C S W : Type} [Fintype C] [Fintype S] [DecidableEq S]

variable {I : Type} [Fintype I] (p : I → C × S → ℝ)
    (put : I → C × S → Bool → C × S) (D : (S → Block W) →ₗ[ℝ] (S → Block W))

end Marginals

section Model
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

def survivorGen : Survivors C S E →ₗ[ℝ] Survivors C S E :=
  killedGen (pBall g J h β) (fun i => writeSpin i.val) (commonD g J h β κ K)

def departure : Survivors C S E →ₗ[ℝ] Exits C S E :=
  exitMap (pBall g J h β) (fun i => writeSpin i.val) (commonD g J h β κ K)

theorem model_generator_identity (a : Side) (y : Survivors C S E) :
    singleL g J h β κ K (survivorMarginal a y) =
      survivorMarginal a (survivorGen g J h β κ K y) +
      outgoingMarginal a (departure g J h β κ K y) := by
  rw [single_of_columns _ _ _ _ (physical_split g J h β κ K)]
  exact two_generator_identity _ _ _ a y

def propagatedExit (a : Side) (T : ℝ) (y : Survivors C S E) (s : ℝ) : OneCopy C S E :=
  blockFlow (singleL g J h β κ K) (T-s)
    (outgoingMarginal a (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y)))

theorem marginal_hasIntegral (a : Side) {T : ℝ} (hT : 0 ≤ T) (y : Survivors C S E) :
    HasBlockIntegral T (propagatedExit g J h β κ K a T y)
      (blockFlow (singleL g J h β κ K) T (survivorMarginal a y) -
       survivorMarginal a (blockFlow (survivorGen g J h β κ K) T y)) :=
  block_stopped_hasIntegral _ _ _ ((outgoingMarginal a).comp (departure g J h β κ K))
    (model_generator_identity g J h β κ K a) hT y

end Model
end
end IsingStability.Stopped.Weighted

/- Lemma45 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

section Pack
variable {I W A : Type} [Fintype I] [Fintype W] [DecidableEq I]

variable [Fintype A]

end Pack

section Model
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

theorem single_flow_packed (t : ℝ) (ht : 0 ≤ t) (z : OneCopy C S E) :
    packBlocks (blockFlow (singleL g J h β κ K) t z) =
      EntryFlow.flow (cutGen g J h β κ K) t (packBlocks z) :=
  blockFlow_restricted _ (cut_invariant g J h β κ K) t ht z

def matrixExit (a : Side) (T : ℝ) (y : Survivors C S E) (s : ℝ) :
    Block (Basis3 C S E) :=
  EntryFlow.flow (cutGen g J h β κ K) (T-s)
    (packBlocks (outgoingMarginal a (departure g J h β κ K
      (blockFlow (survivorGen g J h β κ K) s y))))

theorem matrixExit_eq (a : Side) (T : ℝ) (y : Survivors C S E) (s : ℝ) (hs : s ≤ T) :
    packBlocks (propagatedExit g J h β κ K a T y s) =
      matrixExit g J h β κ K a T y s :=
  single_flow_packed g J h β κ K (T-s) (sub_nonneg.mpr hs) _

theorem matrixExit_hasIntegral (a : Side) {T : ℝ} (hT : 0 ≤ T) (y : Survivors C S E) :
    HasTaggedIntegral T (fun s => EntryFlow.encode (matrixExit g J h β κ K a T y s))
      (EntryFlow.encode
        (EntryFlow.flow (cutGen g J h β κ K) T (packBlocks (survivorMarginal a y)) -
         packBlocks (survivorMarginal a (blockFlow (survivorGen g J h β κ K) T y)))) := by
  have hint := (marginal_hasIntegral g J h β κ K a hT y).pack
  rw [map_sub, single_flow_packed g J h β κ K T hT] at hint
  apply hint.congr
  intro s hs
  exact congrArg EntryFlow.encode (matrixExit_eq g J h β κ K a T y s hs.2)

end Model

end
end IsingStability.Stopped.Weighted

/- StoppedPositive -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

section Marginals
variable {C S W : Type} [Fintype C] [Fintype S] [Fintype W] (a : Side)

variable [DecidableEq S]

end Marginals

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
    [DecidableEq C] [DecidableEq S] [DecidableEq E]
    (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
    (hk : 0 ≤ κ) (hK : IsGKLS K) (a : Side) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors C S E) (hy : ∀ i, psd (y i))

include hk hK hT hy in
theorem survivorFlow_pos (i : Good (Spin C) (Spin S)) :
    psd (blockFlow (survivorGen g J h β κ K) T y i) :=
  killedFlow_pos (pBall g J h β) (fun j => writeSpin j.val) (commonOp g J h β κ K)
    (pBall_mem g J h β) (common_gkls g J h β κ K hk hK) T hT y hy i

include hk hK in
theorem propagatedExit_pos (_hT : 0 ≤ T) (y : Survivors C S E) (hy : ∀ i, psd (y i))
    (s : ℝ) (hs : s ∈ Set.Icc 0 T) (x : Label C S) :
    psd (propagatedExit g J h β κ K a T y s x) := by
  apply singleFlow_pos g J h β κ K hk hK (T-s) (sub_nonneg.mpr hs.2) _ _ x
  apply outgoingMarginal_pos
  exact exit_pos _ _ _ (psd_cone (Spin E)) (pBall_mem g J h β)
    (survivorFlow_pos g J h β κ K hk hK hs.1 y hy)

include hk hK in
theorem propagatedExit_trace_pointwise (s : ℝ) (hs : s ≤ T) :
    (∑ x, matrixTrace _ (propagatedExit g J h β κ K a T y s x)) =
      ∑ e, matrixTrace _ (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e) := by
  rw [propagatedExit, singleFlow_trace g J h β κ K hk hK _ (sub_nonneg.mpr hs),
    outgoingMarginal_trace]

end
end IsingStability.Stopped.Weighted

/- TorusSpeedMass -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

theorem torus_speed_mass_bounds {d L b : ℕ} (hd : 0 < d)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T)
    (η : Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R))
    (ρ : Block (Spin (ExteriorAt (torusDepth j) R))) (hρ : psd ρ)
    (htrace : matrixTrace _ ρ = 1) :
    let g := torusShell d L (by omega) j R
    let G := torusSpeedGeometry (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let ψ := comparisonBallEmbedding j R hb
    let q := torusProb (d := d) (b := b) J h β
    let c := centerCore j R hr
    SpeedMassBounds G ψ (heatThresholds q) J h β (commonOp g J h β κ B)
      T (uTorus d b (by omega) J h β T) c (initialBlocks c η ρ) := by
  have hL : 3 ≤ L := by omega
  let g := torusShell d L hL j R
  let q := torusProb (d := d) (b := b) J h β
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  exact speed_mass_bounds (torusSpeedGeometry hL j R) (comparisonBallEmbedding j R hb)
    (heatThresholds q) J h β _ (common_gkls g J h β κ _ hk hB)
    (heatThresholds_bounds q (torusProb_mem J h β)) (heatThresholds_one q)
    (ballThresholds_mem hL j R hl hb J h β) hd T hT (centerCore j R hr) η ρ hρ htrace
    hJ hβ q (torus_matchesBall hL j R hl hb J h β) _
    (torus_disagreement_limit (by omega : 3 ≤ b) J h β T hJ hβ hT) hr
    (torusSpeedGeometry_layer hL j R)

end
end IsingStability.Stopped.Weighted

/- StoppedTrace -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

def traceEnd (T : ℝ) (y : Survivors C S E) (A : Block (Basis3 C S E)) : ℂ :=
  let L := cutGen g J h β κ K
  matrixTrace _ ((EntryFlow.flow L T (packBlocks (survivorMarginal .first y)) -
    EntryFlow.flow L T (packBlocks (survivorMarginal .second y))) * A)

def traceLive (T : ℝ) (y : Survivors C S E) (A : Block (Basis3 C S E)) : ℂ :=
  let v := blockFlow (survivorGen g J h β κ K) T y
  cqTest A (survivorMarginal .first v) - cqTest A (survivorMarginal .second v)

def traceOut (T : ℝ) (y : Survivors C S E) (A : Block (Basis3 C S E)) (s : ℝ) : ℂ :=
  let z := departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y)
  let D := flowDual (cutGen g J h β κ K) (T-s) A
  cqTest D (outgoingMarginal .first z) - cqTest D (outgoingMarginal .second z)

variable (hk : 0 ≤ κ) (hK : IsGKLS K) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors C S E) (A : Block (Basis3 C S E))

include hk hK hT in
theorem traceOut_hasIntegral :
    HasTaggedIntegral T (traceOut g J h β κ K T y A)
      (traceEnd g J h β κ K T y A - traceLive g J h β κ K T y A) := by
  have hi (a : Side) := hasIntegral_trace_test
    (f := matrixExit g J h β κ K a T y) (matrixExit_hasIntegral g J h β κ K a hT y) A
  have hs := (hi .first).sub (hi .second)
  simp only [Matrix.sub_mul, map_sub] at hs
  rw [sub_sub_sub_comm] at hs
  unfold traceEnd traceLive
  simp only [Matrix.sub_mul, map_sub, cqTest_apply]
  refine hs.congr ?_
  intro s _
  simp only [traceOut, cqTest_apply, matrixExit,
    trace_flow_dual_real _ (cutGen_gkls g J h β κ K hk hK)]

end
end IsingStability.Stopped.Weighted

/-! ## BathNorm -/
/-! # The bound is independent of the transverse split

First pinch by frequency. The spin multiplier is the convex mixture
of the identity and conjugation by Z. Both maps contract the norm.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section
open scoped Matrix.Norms.L2Operator

variable {p₀ : ℝ} [b : Bath p₀] {V : Type} [Fintype V] [DecidableEq V]
    (f : V ≃ V) (spin : V → Bool) (ω : V → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : Function.Involutive f) (hs : ∀ i, spin (f i) = !spin i)
    (hr : ∀ w, r w ∈ Set.Icc 0 1) (hk : 0 ≤ κ)

theorem phase_mix_norm (O : Block V) :
    ‖b.p • O + (1-b.p) • (pauliZ spin * O * pauliZ spin)‖ ≤ ‖O‖ := by
  have hz : ‖pauliZ spin‖ ≤ 1 := by
    rw [pauliZ, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    cases spin i <;> simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg b.lo,
    abs_of_nonneg (sub_nonneg.mpr b.hi)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sandwich_of_le_one _ O hz)
    (sub_nonneg.mpr b.hi))).trans_eq (by ring)

theorem pauliGain_mix (O : Block V) :
    let M := (Matrix.diagonal fun i => (r (ω i) : ℂ)) *
      labelPinch ω (Finset.univ.image ω) (relabelBlock f.symm O)
    pauliGain f spin ω r O = b.p • M + (1-b.p) • (pauliZ spin * M * pauliZ spin) := by
  intro M
  ext i j
  simp only [pauliGain,Matrix.of_apply,M,Matrix.add_apply,Matrix.smul_apply,pauliZ,
    Matrix.mul_diagonal,Matrix.diagonal_mul,labelPinch_image,relabelBlock_apply,
    Equiv.symm_symm,Complex.real_smul]
  by_cases he : ω i = ω j
  · cases hi : spin i <;> cases hj : spin j <;> simp [he] <;> ring
  · simp [he]

include hr in
theorem pauliGain_norm (O : Block V) : ‖pauliGain f spin ω r O‖ ≤ ‖O‖ := by
  rw [pauliGain_mix]
  refine (phase_mix_norm spin _).trans ((Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (diagonal_rate_norm ω r hr)).trans ?_))
  exact (labelPinch_norm _ _ _).trans (relabelBlock_norm _ _).le

include hr hk in
theorem heisenbergSite_norm (O : Block V) :
    ‖heisenbergSite f spin ω r κ O‖ ≤ (2 + 2 * κ) * ‖O‖ := by
  let C := Matrix.diagonal fun i => (r (ω i) : ℂ)
  have hc : ‖C‖ ≤ 1 := diagonal_rate_norm ω r hr
  have hz : ‖pauliZ spin‖ ≤ 1 := by
    rw [pauliZ, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    cases spin i <;> simp
  have h1 : ‖(1/2:ℝ) • (C * O + O * C)‖ ≤ ‖O‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    have h2 : ‖C * O + O * C‖ ≤ ‖O‖ + ‖O‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc))
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)))
    linarith
  have h3 : ‖κ • (pauliZ spin * O * pauliZ spin - O)‖ ≤ κ * (‖O‖ + ‖O‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_sandwich_of_le_one _ O hz) le_rfl)) hk
  unfold heisenbergSite
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (pauliGain_norm f spin ω r hr O) h1)) h3).trans ?_)
  exact le_of_eq (by ring)

end
end IsingStability.Stopped.Weighted

/-! ## BathTorus -/
/-! # Unequal transverse weights

The following results specialize the argument of TorusDavies, DaviesSupport, SiteLocality, DaviesBasis, SiteCovariance
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- TorusDavies -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

theorem siteOp_relabel {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A ≃ A) (g : B ≃ B) (s : A → Bool) (u : B → Bool)
    (a : A → ℝ) (b : B → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (hf : ∀ x, e (f x) = g (e x)) (hs : ∀ x, s x = u (e x)) (ha : ∀ x, a x = b (e x)) :
    relabelOp e (siteOp f s a r κ) = siteOp g u b r κ := by
  apply LinearMap.ext
  intro M
  ext x y
  simp only [relabelOp_eval, relabelBlock_apply, siteOp_apply, Equiv.symm_symm, hs, ha, hf,
    Equiv.apply_symm_apply]

variable {d L : ℕ} (J h β κ : ℝ)

def torusSiteGen (i : TorusSite d L) : EndBlock (Spin (TorusSite d L)) :=
  siteOp (fullFlip i) (fun σ => σ i) (torusLoss J h i) (isingRate β) κ

theorem torusSiteGen_gkls (hk : 0 ≤ κ) (i : TorusSite d L) :
    IsGKLS (torusSiteGen J h β κ i) := by
  apply siteOp_gkls _ _ _ _ _ (fullFlip_involutive i) _ (fun w => (isingRate_pos β w).le) hk
  intro σ
  exact Function.update_self _ _ _

theorem torusSiteGen_dual (i : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) O =
      heisenbergSite (fullFlip i) (fun σ => σ i) (torusLoss J h i) (isingRate β) κ O := by
  apply observableDual_site _ _ _ _ _ (fullFlip_involutive i)
  intro σ
  exact Function.update_self _ _ _

section Charts

theorem relabel_torus_site (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ)
    (i : ChartSite (torusDepth j) R) :
    relabelOp (torusChart j R) (physicalSite (torusShell d L hL j R) J h β κ i) =
      torusSiteGen J h β κ (depthChart (torusDepth j) R i) := by
  exact siteOp_relabel _ _ _ _ _ _ _ _ _ (ballChart_flip _ i)
    (fun x => by rw [torusChart, ballChart_apply, Equiv.symm_apply_apply])
    (torus_physicalLoss J h hL j R i)

end Charts

theorem relabel_torus_sites (hL : 3 ≤ L) (j : TorusSite d L) (R : ℕ) (J h β κ : ℝ) :
    relabelOp (torusChart j R) (∑ i, physicalSite (torusShell d L hL j R) J h β κ i) =
      ∑ i, torusSiteGen J h β κ i := by
  rw [relabelOp, map_sum]
  exact Fintype.sum_equiv (depthChart (torusDepth j) R) _ _
    (relabel_torus_site J h β κ hL j R)

end
end IsingStability.Stopped.Weighted

/- DaviesSupport -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

section Restriction

variable {V : Type} (P : V → Prop) [DecidablePred P]

variable [DecidableEq V]

end Restriction

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

def localSiteGen : EndBlock (Spin {k // k ∈ closedNbr i}) :=
  let j : {k // k ∈ closedNbr i} := ⟨i, Finset.mem_insert_self _ _⟩
  siteOp (fullFlip j) (fun u => u j) (localLoss J h i) (isingRate β) κ

theorem localSiteGen_gkls (hk : 0 ≤ κ) : IsGKLS (localSiteGen J h β κ i) := by
  unfold localSiteGen
  apply siteOp_gkls _ _ _ _ _ (fullFlip_involutive _) _ (fun w => (isingRate_pos β w).le) hk
  intro σ
  exact Function.update_self _ _ _

theorem torusSiteGen_eq_onSupport :
    torusSiteGen J h β κ i =
      onSupport (fun k => k ∈ closedNbr i) (localSiteGen J h β κ i) := by
  apply LinearMap.ext
  intro M
  ext σ τ
  have hi : i ∈ closedNbr i := Finset.mem_insert_self _ _
  simp only [onSupport_patch, torusSiteGen, localSiteGen, siteOp_apply, Matrix.of_apply,
    fullFlip_inside_restrict (fun k => k ∈ closedNbr i) i hi, localLoss_restrict,
    supportPatch_inside_flip (fun k => k ∈ closedNbr i) i hi, supportPatch_restrict]

theorem torusSiteGen_local (J h β κ : ℝ) (hk : 0 ≤ κ) (i : TorusSite d L) :
    ∃ D : EndBlock (Spin {k // k ∈ closedNbr i}),
      IsGKLS D ∧ torusSiteGen J h β κ i = onSupport (fun k => k ∈ closedNbr i) D :=
  ⟨localSiteGen J h β κ i, localSiteGen_gkls J h β κ i hk,
    torusSiteGen_eq_onSupport J h β κ i⟩

end
end IsingStability.Stopped.Weighted

/- SiteLocality -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

theorem torusSiteGen_entry (O : Block (Spin (TorusSite d L))) (σ τ : Spin (TorusSite d L)) :
    observableDual (torusSiteGen J h β κ i) O σ τ =
      (if torusLoss J h i σ = torusLoss J h i τ then
        (if σ i = τ i then 1 else 2*bath.p-1 : ℝ) • isingRate β (torusLoss J h i σ) • O (fullFlip i σ) (fullFlip i τ) else 0) -
      ((isingRate β (torusLoss J h i σ) + isingRate β (torusLoss J h i τ)) / 2) • O σ τ -
      (if σ i = τ i then 0 else 2 * κ : ℝ) • O σ τ := by
  rw [torusSiteGen_dual]
  exact heisenbergSite_apply _ _ _ _ _ O σ τ

theorem torusSite_Z_comm (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) (spinAd k true O) =
      spinAd k true (observableDual (torusSiteGen J h β κ i) O) := by
  ext σ τ
  simp only [torusSiteGen_entry, spinAd_Z_apply, fullFlip_agree]
  by_cases he : σ k = τ k
  · simp [he]
  · simp only [he, ↓reduceIte, smul_neg]
    split_ifs <;> abel

theorem torusSiteGen_disjoint (k : TorusSite d L) (hk : k ∉ closedNbr i) (z : Bool)
    (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) (spinAd k z O) =
      spinAd k z (observableDual (torusSiteGen J h β κ i) O) := by
  cases z
  · have hω (σ : Spin (TorusSite d L)) : torusLoss J h i (fullFlip k σ) = torusLoss J h i σ := by
      refine torusLoss_local J h i _ _ fun l hl => ?_
      have hne : l ≠ k := fun eq => hk (eq ▸ hl)
      exact Function.update_of_ne hne _ _
    ext σ τ
    simp only [torusSiteGen_entry, spinAd_X_apply, fullFlip_agree, hω, fullFlip_comm k i]
  · exact torusSite_Z_comm J h β κ i k O

theorem torusSiteGen_kills (O : Block (Spin (TorusSite d L)))
    (hO : ∀ k ∈ closedNbr i, ∀ z, spinAd k z O = O) :
    observableDual (torusSiteGen J h β κ i) O = 0 := by
  ext σ τ
  have hi : i ∈ closedNbr i := Finset.mem_insert_self _ _
  have hx := congrArg (fun M : Block (Spin (TorusSite d L)) => M σ τ) (hO i hi false)
  change spinAd i false O σ τ = O σ τ at hx
  rw [spinAd_X_apply] at hx
  rw [torusSiteGen_entry, hx, Matrix.zero_apply]
  by_cases he : ∀ k ∈ closedNbr i, σ k = τ k
  · simp [he i hi, torusLoss_local J h i σ τ he, add_self_div_two]
  · push Not at he
    obtain ⟨k,hk,hne⟩ := he
    have hz : spinAd k true O σ τ = O σ τ := by rw [hO k hk]
    rw [spinAd_Z_apply, ite_eq_right hne] at hz
    have ho : O σ τ = 0 := neg_eq_self.mp hz
    simp [ho]

end
end IsingStability.Stopped.Weighted

/- DaviesBasis -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

theorem torusSite_diagonal (f : Spin (TorusSite d L) → ℂ) :
    observableDual (torusSiteGen J h β κ i) (Matrix.diagonal f) =
      Matrix.diagonal (fun σ => isingRate β (torusLoss J h i σ) •
        (f (fullFlip i σ) - f σ)) := by
  ext σ τ
  rw [torusSiteGen_entry]
  by_cases hστ : σ = τ
  · subst τ
    simp [add_self_div_two, smul_sub]
  · have hne : fullFlip i σ ≠ fullFlip i τ := (fullFlip i).injective.ne hστ
    simp [Matrix.diagonal_apply_ne _ hστ, Matrix.diagonal_apply_ne _ hne]

variable (η : Spin {k // k ∈ closedNbr i}) (ρ : Block (Spin {k // k ∉ closedNbr i}))

end
end IsingStability.Stopped.Weighted

/- SiteCovariance -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

theorem torusSiteGen_split (O : Block (Spin (TorusSite d L))) :
    observableDual (torusSiteGen J h β κ i) O =
      observableDual (torusSiteGen J h β 0 i) O + κ • (spinAd i true O - O) := by
  rw [torusSiteGen_dual, torusSiteGen_dual]
  simp only [heisenbergSite, zero_smul, add_zero]
  rfl

theorem torusSiteGen_defect (k : TorusSite d L) (z : Bool)
    (O : Block (Spin (TorusSite d L))) :
    spinAd k z (observableDual (torusSiteGen J h β κ i) O) -
      observableDual (torusSiteGen J h β κ i) (spinAd k z O) =
    spinAd k z (observableDual (torusSiteGen J h β 0 i) O) -
      observableDual (torusSiteGen J h β 0 i) (spinAd k z O) := by
  rw [torusSiteGen_split J h β κ i O, torusSiteGen_split J h β κ i (spinAd k z O),
    map_add, map_smul, map_sub, spinAd_comm k z i true]
  abel

end
end IsingStability.Stopped.Weighted

/-! ## BathOdd -/
/-! # Exactly the balanced part contributes the uniform odd damping

The heavier transverse branch remains in the contractive generator.
The scalar decay condition is equivalent to positive dephasing or
positive weight of both transverse branches.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀]

class Damped (κ : ℝ) : Prop where
  enabled : 0 < κ ∨ 0 < weight

def dephasingRate (d : ℕ) (J h β κ : ℝ) : ℝ := 2 * κ + weight * rateFloor d J h β

theorem dephasingRate_pos (d : ℕ) (J h β κ : ℝ) [a : Damped κ] (hk : 0 ≤ κ) :
    0 < dephasingRate d J h β κ := by
  rcases a.enabled with hκ|hw
  · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg weight_nonneg (rateFloor_pos _ _ _ _).le)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hw (rateFloor_pos _ _ _ _))

theorem damped_iff (d : ℕ) (J h β κ : ℝ) (hk : 0 ≤ κ) :
    Damped κ ↔ 0 < dephasingRate d J h β κ := by
  constructor
  · intro hD
    exact dephasingRate_pos d J h β κ hk
  · intro hα
    refine ⟨or_iff_not_imp_left.mpr fun hκ => ?_⟩
    have he := le_antisymm (le_of_not_gt hκ) hk
    rw [dephasingRate,he,mul_zero,zero_add] at hα
    exact pos_of_mul_pos_left hα (rateFloor_pos _ _ _ _).le

variable {d L : ℕ} (J h β κ : ℝ) (i : TorusSite d L)

def siteRest : EndBlock (Spin (TorusSite d L)) :=
  residue (fullFlip i) (fun σ => σ i) (torusLoss J h i) (isingRate β)

theorem siteRest_gkls : IsGKLS (siteRest J h β i) :=
  residue_gkls _ _ _ _ (fullFlip_involutive i) (fun _ => Function.update_self _ _ _)
    (fun w => (isingRate_pos β w).le)

theorem site_split_zero :
    torusSiteGen J h β 0 i =
    weight • IsingStability.Stopped.torusSiteGen J h β 0 i + siteRest J h β i := by
  rw [torusSiteGen, siteOp_split _ _ _ _ _ (fullFlip_involutive i)
    (fun _ => Function.update_self _ _ _), zero_smul, add_zero]
  rfl

theorem siteRest_Z_comm (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    observableDual (siteRest J h β i) (spinAd k true O) =
      spinAd k true (observableDual (siteRest J h β i) O) := by
  have h₁ := torusSite_Z_comm J h β 0 i k O
  rw [site_split_zero,dual_add,dual_smul,LinearMap.add_apply,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,
      IsingStability.Stopped.torusSite_Z_comm] at h₁
  exact add_left_cancel h₁

def siteDamping (σ : Spin (TorusSite d L)) : ℝ :=
  weight * IsingStability.Stopped.siteDamping J h β i σ

theorem siteDamping_nonneg (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (j : TorusSite d L) (σ : Spin (TorusSite d L)) :
    0 ≤ siteDamping J h β j σ :=
  mul_nonneg weight_nonneg (IsingStability.Stopped.siteDamping_nonneg J h β hL hJ hb j σ)

theorem torusSiteGen_odd (g : Block (Spin (TorusSite d L))) (hg : spinAd i true g = -g) :
    observableDual (torusSiteGen J h β κ i) g =
      observableDual (siteRest J h β i) g +
      (-(Matrix.diagonal (fun σ => (siteDamping J h β i σ : ℂ)) * g +
        g * Matrix.diagonal (fun σ => (siteDamping J h β i σ : ℂ))) -
      dephasingRate d J h β κ • g) := by
  rw [torusSiteGen_split,hg,site_split_zero,dual_add,dual_smul,LinearMap.add_apply,
    LinearMap.smul_apply,IsingStability.Stopped.torusSiteGen_odd J h β 0 i g hg]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul,siteDamping,dephasingRate,
    IsingStability.Stopped.dephasingRate,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_zero,Complex.ofReal_ofNat]
  ring

end
end IsingStability.Stopped.Weighted

/-! ## BathPropagation -/
/-! # Unequal transverse weights

The following results specialize the argument of TorusDefect, Lemma33, DephasingComm, DephasingLoad
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- TorusDefect -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d L : ℕ} (J h β κ : ℝ)

theorem torusSite_norm (hk : 0 ≤ κ) (i : TorusSite d L)
    (O : Block (Spin (TorusSite d L))) :
    ‖observableDual (torusSiteGen J h β κ i) O‖ ≤ (2+2*κ)*‖O‖ := by
  rw [torusSiteGen_dual]
  exact heisenbergSite_norm _ _ _ _ _
    (isingRate_mem β) hk O

theorem torusSite_inducedNorm (hk : 0 ≤ κ) (i : TorusSite d L) :
    inducedNorm (observableDual (torusSiteGen J h β κ i)) ≤ 2 + 2 * κ :=
  inducedNorm_le _ _ (by positivity) (torusSite_norm J h β κ hk i)

theorem torusSite_defectCost (i k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    defectCost (torusSiteGen J h β κ i) k O ≤
      2 * ∑ l, (if k ∈ closedNbr i ∧ l ∈ closedNbr i then (1:ℝ) else 0) * fullQ l O := by
  have hb := local_defect_bound (fun l => l ∈ closedNbr i)
    (observableDual (torusSiteGen J h β 0 i)) 2 (by norm_num)
    (fun M => by simpa using torusSite_norm J h β 0 le_rfl i M)
    (fun M => torusSiteGen_kills J h β 0 i _ (pauliAverage_fixed _ M))
    (torusSiteGen_disjoint J h β 0 i) k false O
  unfold defectCost spinDefect
  rw [← torusSite_Z_comm, sub_self, norm_zero, add_zero, torusSiteGen_defect]
  refine hb.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by split <;> simp

theorem davies_defect_sum (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    defectCost (∑ i, torusSiteGen J h β κ i) k O ≤
      ∑ l, 2 * pairLoad (fun i a => a ∈ closedNbr i) (fun _ => 1) k l * fullQ l O :=
  defectCost_subfamily (fun i a => a ∈ closedNbr i) (fun _ => 1) (torusSiteGen J h β κ)
    Finset.univ k O (fun i => torusSite_defectCost J h β κ i k O)

variable (ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)] (s : Finset A)

def familyGen : EndBlock (Spin (TorusSite d L)) :=
  (∑ i, torusSiteGen J h β κ i) + ε • ∑ a ∈ s, onSupport (P a) (K a)

omit [Fintype A] in
theorem familyGen_gkls (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) :
    IsGKLS (familyGen J h β κ ε P K s) :=
  .add (.sum _ _ fun i _ => torusSiteGen_gkls J h β κ hk i)
    (.scale he (.sum _ _ fun a _ => onSupport_gkls (P a) (hK a)))

theorem familyGen_defect (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
    (k : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    defectCost (familyGen J h β κ ε P K s) k O ≤
      ∑ l, reducedMatrix P (perturbWeight P K) k l * fullQ l O := by
  unfold familyGen
  refine (defectCost_add _ _ k O).trans ?_
  simp only [reducedMatrix, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  exact add_le_add (davies_defect_sum J h β κ k O)
    (perturb_family_bound P K hK ε he he1 s k O)

end
end IsingStability.Stopped.Weighted

/- Lemma33 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ}

variable (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))

include hk he he1 hK in
theorem reduced_pointwise (s : Finset A) (t : ℝ) (ht : 0 ≤ t)
    (O : Block (Spin (TorusSite d L))) (k : TorusSite d L) :
    fullQ k (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t O) ≤
      ∑ l, propExp (reducedMatrix P (perturbWeight P K)) t k l * fullQ l O :=
  flow_propagate _ (familyGen_gkls J h β κ ε P K s hk he hK) _
    (reducedMatrix_nonneg P _ (perturbWeight_nonneg P K))
    (familyGen_defect J h β κ ε P K s he he1 hK) t ht O k

include hk he he1 hK in
theorem family_pointwise (s : Finset A) (t : ℝ) (ht : 0 ≤ t)
    (O : Block (Spin (TorusSite d L))) (k : TorusSite d L) :
    fullQ k (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t O) ≤
      ∑ l, propExp (propMatrix κ P (perturbWeight P K)) t k l * fullQ l O :=
  (reduced_pointwise J h β κ ε P K hk he he1 hK s t ht O k).trans
    (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
      (reducedExp_le κ P _ hk (perturbWeight_nonneg P K) t ht k l) (fullQ_nonneg l O))

variable (hL : 3 ≤ L) (H : ℝ) (hH : 0 ≤ H) (hb : WeightBound P (perturbWeight P K) H)

include hk he he1 hK hL hH hb in
theorem reduced_propagation_bound (s : Finset A) :
    PropagationBounds (familyGen J h β κ ε P K s)
      (reducedMatrix P (perturbWeight P K)) (reducedRate d H) :=
  assemble_propagation _ _ _ (reducedMatrix_nonneg P _ (perturbWeight_nonneg P K))
    (reducedRate_nonneg d H hH) (reducedMatrix_column hL P _ H hb)
    (reduced_pointwise J h β κ ε P K hk he he1 hK s)

include hk he he1 hK hL hH hb in
theorem common_propagation_bound (s : Finset A) :
    PropagationBounds (familyGen J h β κ ε P K s)
      (propMatrix κ P (perturbWeight P K)) (propRate d κ H) :=
  assemble_propagation _ _ _ (propMatrix_nonneg κ P _ hk (perturbWeight_nonneg P K))
    (propRate_nonneg d κ H hk hH) (propMatrix_column hL κ P _ H hk (perturbWeight_nonneg P K) hb)
    (family_pointwise J h β κ ε P K hk he he1 hK s)

end
end IsingStability.Stopped.Weighted

/- DephasingComm -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hK : ∀ a, IsGKLS (K a)) (i : TorusSite d L)
    (hi : ∀ a ∈ s, ¬ P a i)

include hK hi in
theorem familyGen_Z_comm (O : Block (Spin (TorusSite d L))) :
    observableDual (familyGen J h β κ ε P K s) (spinAd i true O) =
      spinAd i true (observableDual (familyGen J h β κ ε P K s) O) := by
  simp only [familyGen, dual_add, dual_smul, dual_sum, LinearMap.add_apply,
    LinearMap.smul_apply, sum_at, map_add, map_smul, map_sum, torusSite_Z_comm]
  congr 2
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [observableDual_onSupport (P a) (K a) (hK a)]
  exact support_disjoint_comm (P a) _ i (hi a ha) true O

include hK hi in
theorem family_Z_comm (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t (spinAd i true O) =
      spinAd i true (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) t O) :=
  flow_Z_comm _ i (familyGen_Z_comm J h β κ ε P K s hK i hi) t O

include hK hi in
theorem family_deltaZ_comm (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    let D := observableDual (familyGen J h β κ ε P K s)
    EntryFlow.flow D t (spinAd i true O - O) =
      spinAd i true (EntryFlow.flow D t O) - EntryFlow.flow D t O := by
  intro D
  rw [← flowLinear_apply, map_sub, flowLinear_apply, flowLinear_apply]
  exact congrArg (· - EntryFlow.flow D t O) (family_Z_comm J h β κ ε P K s hK i hi t O)

end
end IsingStability.Stopped.Weighted

/- DephasingLoad -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
  [∀ a, DecidablePred (P a)] (s : Finset A) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))

omit [Fintype A] in
theorem dephasing_defect_eq (i : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    spinDefect (observableDual (familyGen J h β κ ε P K s)) i true O =
      ε • ∑ a ∈ s, spinDefect (observableDual (onSupport (P a) (K a))) i true O := by
  simp only [familyGen, spinDefect, dual_add, dual_smul, dual_sum,
    LinearMap.add_apply, LinearMap.smul_apply, sum_at, map_add, map_smul, map_sum,
    torusSite_Z_comm, add_sub_add_left_eq_sub, smul_sub, Finset.sum_sub_distrib]

include he hK in
theorem dephasing_site_load (i : TorusSite d L) (O : Block (Spin (TorusSite d L))) :
    ‖spinDefect (observableDual (familyGen J h β κ ε P K s)) i true O‖ ≤
      ε * ∑ l, pairLoad P (perturbWeight P K) i l * fullQ l O := by
  rw [dephasing_defect_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg he]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) he
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => norm_nonneg _)).trans ?_
  refine (Finset.sum_le_sum fun a _ => perturb_defect_bound (P a) (K a) (hK a) i true O).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [pairLoad, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : P a i ∧ P a l <;> simp only [ha, ↓reduceIte, perturbWeight, le_refl]

include he hK in
theorem dephasing_load (H : ℝ) (hb : WeightBound P (perturbWeight P K) H)
    (O : Block (Spin (TorusSite d L))) :
    (∑ i, ‖spinDefect (observableDual (familyGen J h β κ ε P K s)) i true O‖) ≤
      ε * H * totalQ O := by
  refine (Finset.sum_le_sum fun i _ => dephasing_site_load J h β κ ε P K s he hK i O).trans ?_
  rw [← Finset.mul_sum, mul_assoc, Finset.sum_comm, totalQ]
  refine mul_le_mul_of_nonneg_left ?_ he
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.sum_mul, pairLoad_column]
  exact mul_le_mul_of_nonneg_right (hb l) (fullQ_nonneg l O)

end
end IsingStability.Stopped.Weighted

/-! ## BathDamping -/
/-! # Infinitesimal dephasing in the presence of the dominant branch

Only the balanced part and the longitudinal term are removed from the
contractive generator used in the differential comparison.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator

variable {p₀ : ℝ} [bath : Bath p₀] {d L : ℕ}

set_option maxHeartbeats 1000000 in
theorem dephasing_increment (J h β κ ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (i : TorusSite d L) (O : Block (Spin (TorusSite d L)))
    (t : ℝ) (η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), fullZ i Y - fullZ i (EntryFlow.flow D (t-r) O) ≤
      r * ((‖spinDefect D i true Y‖ - dephasingRate d J h β κ * fullZ i Y) + η) := by
  intro D Y
  let M := (∑ k ∈ Finset.univ.erase i, torusSiteGen J h β κ k) +
    ε • ∑ a ∈ s, onSupport (P a) (K a)
  have hM : IsGKLS M :=
    .add (.sum _ _ fun k _ => torusSiteGen_gkls J h β κ hk k)
      (.scale he (.sum _ _ fun a _ => onSupport_gkls (P a) (hK a)))
  have hs : D = observableDual M + observableDual (torusSiteGen J h β κ i) := by
    rw [← dual_add]
    unfold D M familyGen
    rw [add_right_comm _ _ (torusSiteGen J h β κ i), Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  let g (u : ℝ) := spinAd i true (EntryFlow.flow D u O) - EntryFlow.flow D u O
  refine damped_increment (M + siteRest J h β i) (.add hM (siteRest_gkls J h β i)) (siteDamping J h β i)
    (siteDamping_nonneg J h β hL hJ hb i) (dephasingRate d J h β κ) g t
    (spinDefect D i true Y) ?_ η hη
  apply (deltaZ_backward_deriv D i O t).congr_deriv
  change -(D (spinAd i true Y - Y) + spinDefect D i true Y) = _
  have hsplit (B : Block (Spin (TorusSite d L))) :
      D B = observableDual M B + observableDual (torusSiteGen J h β κ i) B := by
    rw [hs, LinearMap.add_apply]
  rw [hsplit (spinAd i true Y - Y), torusSiteGen_odd J h β κ i _ (by rw [map_sub, spinAd_involutive, neg_sub]),
    dual_add M (siteRest J h β i), LinearMap.add_apply]
  dsimp only [g, Y]
  abel

end
end IsingStability.Stopped.Weighted

/-! ## BathDecay -/
/-! # Unequal transverse weights

The following results specialize the argument of DephasingSite, DephasingTotal, Lemma34
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- DephasingSite -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ}

theorem dephasing_site (J h β κ ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)] (s : Finset A)
    (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (i : TorusSite d L) (hi : ∀ a ∈ s, ¬ P a i)
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) :
    fullZ i (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) T O) ≤
      Real.exp (-(dephasingRate d J h β κ) * T) * fullZ i O := by
  let D := observableDual (familyGen J h β κ ε P K s)
  have hc (Y) : spinDefect D i true Y = 0 :=
    sub_eq_zero.mpr (familyGen_Z_comm J h β κ ε P K s hK i hi Y).symm
  have hu := damped_decay (dephasingRate d J h β κ) T hT
    (fun t => fullZ i (EntryFlow.flow D t O)) (flow_fullZ_cont O D i) (by
      intro t _ _ η hη
      have hs := dephasing_increment J h β κ ε P K s hL hJ hb hk he hK i O t η hη
      dsimp only at hs
      rw [hc, norm_zero] at hs
      exact hs)
  rwa [entryFlow_at_zero] at hu

end
end IsingStability.Stopped.Weighted

/- DephasingTotal -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (s : Finset A) (hL : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (H : ℝ) (hload : WeightBound P (perturbWeight P K) H)
    (O : Block (Spin (TorusSite d L)))

include hL hJ hb hk he hK hload in
theorem dephasing_total_increment (t η : ℝ) (hη : 0 < η) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let Y := EntryFlow.flow D t O
    ∀ᶠ r in 𝓝[>] (0 : ℝ), totalZ Y - totalZ (EntryFlow.flow D (t-r) O) ≤
      r * (ε * H * totalQ Y - dephasingRate d J h β κ * totalZ Y + η) := by
  intro D Y
  have hs := backward_sum (fun i u => fullZ i (EntryFlow.flow D u O))
    (fun i => ‖spinDefect D i true Y‖ - dephasingRate d J h β κ * fullZ i Y) t
    (fun i => dephasing_increment J h β κ ε P K s hL hJ hb hk he hK i O t) η hη
  filter_upwards [hs, eventually_mem_nhdsWithin] with r hr hp
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub
    (dephasing_load J h β κ ε P K s he hK H hload Y) le_rfl) le_rfl)
    (le_of_lt (show 0 < r from hp)))

include hL hJ hb hk he hK hload in
theorem dephasing_weighted (T : ℝ) (hT : 0 ≤ T) :
    let D := observableDual (familyGen J h β κ ε P K s)
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow D T O) ≤ Real.exp (-α*T) * totalZ O +
      ε * H * taggedIntegral T (fun t => Real.exp (-α*(T-t)) * totalQ (EntryFlow.flow D t O)) := by
  intro D α
  have hu := damped_forcing α T hT _ _ (ε * H) (flow_totalZ_cont O D) (flow_totalQ_cont O D)
    (dephasing_total_increment J h β κ ε P K s hL hJ hb hk he hK H hload O)
  rwa [entryFlow_at_zero] at hu

end
end IsingStability.Stopped.Weighted

/- Lemma34 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hL : 3 ≤ L) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (H : ℝ) (hH : 0 ≤ H)
    (hload : WeightBound P (perturbWeight P K) H)
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_family [Damped κ] (s : Finset A) :
    DephasingBounds (observableDual (familyGen J h β κ ε P K s))
      (dephasingRate d J h β κ) (ε * H) T O := by
  let D := observableDual (familyGen J h β κ ε P K s)
  let α := dephasingRate d J h β κ
  have ha : 0 < α := dephasingRate_pos d J h β κ hk
  have hi := continuous_hasTaggedIntegral _ (flow_totalQ_cont O D) T hT
  have hw := continuous_hasTaggedIntegral _ ((decayKernel_cont α T).mul
    (flow_totalQ_cont O D)) T hT
  have hu := dephasing_weighted J h β κ ε P K s hL hJ hβ hk he hK H hload O T hT
  refine ⟨hi, hw, hu, hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hw.mono_real hi hT ?_) (mul_nonneg he hH)))⟩
  intro t ht
  exact mul_le_of_le_one_left (totalQ_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr ht.2)))

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_bounds [Damped κ] :
    (∀ (s : Finset A) (i : TorusSite d L), (∀ a ∈ s, ¬ P a i) →
      let D := observableDual (familyGen J h β κ ε P K s)
      EntryFlow.flow D T (spinAd i true O - O) =
        spinAd i true (EntryFlow.flow D T O) - EntryFlow.flow D T O ∧
      fullZ i (EntryFlow.flow D T O) ≤
        Real.exp (-(dephasingRate d J h β κ) * T) * fullZ i O) ∧
    DephasingBounds (observableDual (familyGen J h β κ ε P K Finset.univ))
      (dephasingRate d J h β κ) (ε * H) T O := by
  refine ⟨fun s i hi => ?_, dephasing_family J h β κ ε P K hL hJ hβ hk he hK
    H hH hload T hT O Finset.univ⟩
  exact ⟨family_deltaZ_comm J h β κ ε P K s hK i hi T O,
    dephasing_site J h β κ ε P K s hL hJ hβ hk he hK i hi T hT O⟩

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_explicit [Damped κ] (he1 : ε ≤ 1) (s : Finset A) :
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K s)) T O) ≤
      Real.exp (-α*T) * totalZ O + ε * H * dampedBudget α (reducedRate d H) T * totalQ O := by
  intro α
  have hx := dephasing_family J h β κ ε P K hL hJ hβ hk he hK H hH hload T hT O s
  have hp := reduced_propagation_bound J h β κ ε P K hk he he1 hK hL H hH hload s
  have hi := dampedBudget_integral α (reducedRate d H) T
    (dephasingRate_pos d J h β κ hk) (reducedRate_pos d H hH) hT (totalQ O)
  rw [mul_assoc (ε * H)]
  exact hx.weighted.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx.weightedIntegral.mono_real hi hT (fun t ht =>
      mul_le_mul_of_nonneg_left (hp.total t ht.1 O) (Real.exp_pos _).le)) (mul_nonneg he hH)))

include hL hJ hβ hk he hK hH hload hT in
theorem dephasing_original_budget [Damped κ] (he1 : ε ≤ 1) :
    let α := dephasingRate d J h β κ
    totalZ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      Real.exp (-α*T) * totalZ O + ε * H * expBudget (propRate d κ H) T * totalQ O := by
  intro α
  have hx := (dephasing_bounds J h β κ ε P K hL hJ hβ hk he hK H hH hload T hT O).2
  have hp := common_propagation_bound J h β κ ε P K hk he he1 hK hL H hH hload Finset.univ
  have hi := expBudget_integral (propRate d κ H) T (propRate_pos d κ H hk hH) hT (totalQ O)
  rw [mul_assoc (ε * H)]
  exact hx.original.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hx.integral.mono_real hi hT (fun t ht => hp.total t ht.1 O)) (mul_nonneg he hH)))

end
end IsingStability.Stopped.Weighted

/-! ## BathTrace -/
/-! # Unequal transverse weights

The following results specialize the argument of ExitApplications, IntegratedTelescope, CenterTrace, TorusTrace
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- ExitApplications -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

def fluxAt (y : Survivors C S E) (s : ℝ) : ℂ :=
  ∑ e, matrixTrace _ (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e)

def remainingOsc (T : ℝ) (A : Block (Basis3 C S E)) (s : ℝ) : ℝ :=
  ∑ i, xOsc i (flowDual (cutGen g J h β κ K) (T-s) A)

variable (hk : 0 ≤ κ) (hK : IsGKLS K) {T : ℝ} (hT : 0 ≤ T)
    (y : Survivors C S E) (hy : ∀ i, psd (y i)) (A : Block (Basis3 C S E))

include hk hK hy in
theorem departure_psd {s : ℝ} (hs : 0 ≤ s) :
    ∀ e, psd (departure g J h β κ K (blockFlow (survivorGen g J h β κ K) s y) e) :=
  exit_pos _ _ _ (psd_cone (Spin E)) (pBall_mem g J h β)
    (survivorFlow_pos g J h β κ K hk hK hs y hy)

include hk hK hy in
theorem fluxAt_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ (fluxAt g J h β κ K y s).re := by
  rw [fluxAt, Complex.re_sum]
  exact Finset.sum_nonneg fun e _ =>
    psd_trace_nonneg (departure_psd g J h β κ K hk hK y hy hs e)

include hk hK hy in
theorem traceOut_osc_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    ‖traceOut g J h β κ K T y A s‖ ≤
      (fluxAt g J h β κ K y s).re * remainingOsc g J h β κ K T A s := by
  have ht := exit_mass_telescope _ (departure_psd g J h β κ K hk hK y hy hs.1)
    (flowDual (cutGen g J h β κ K) (T-s) A)
  rw [marginalGap_eq] at ht
  exact ht

include hk hK in
theorem traceOut_propagated (s : ℝ) (hs : s ≤ T) :
    traceOut g J h β κ K T y A s =
      cqTest A (propagatedExit g J h β κ K .first T y s) -
      cqTest A (propagatedExit g J h β κ K .second T y s) := by
  simp only [cqTest_apply, matrixExit_eq g J h β κ K _ T y s hs, matrixExit, traceOut,
    trace_flow_dual_real _ (cutGen_gkls g J h β κ K hk hK)]

include hk hK hy in
theorem traceOut_global_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    ‖traceOut g J h β κ K T y A s‖ ≤ (fluxAt g J h β κ K y s).re * (2 * ‖A‖) := by
  have ha (a : Side) : ‖cqTest A (propagatedExit g J h β κ K a T y s)‖ ≤
      (fluxAt g J h β κ K y s).re * ‖A‖ := by
    have hp := pack_psd (propagatedExit_pos g J h β κ K hk hK a (hs.1.trans hs.2) y hy s hs)
    have he := psd_trace_mul_bound _ A hp
    rw [pack_trace, propagatedExit_trace_pointwise g J h β κ K hk hK a y s hs.2] at he
    exact he
  rw [traceOut_propagated g J h β κ K hk hK y A s hs.2, two_mul, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (ha .first) (ha .second))

include hk hK hy in
theorem traceOut_min_bound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
    ‖traceOut g J h β κ K T y A s‖ ≤ (fluxAt g J h β κ K y s).re *
      min (remainingOsc g J h β κ K T A s) (2 * ‖A‖) := by
  rw [mul_min_of_nonneg _ _ (fluxAt_nonneg g J h β κ K hk hK y hy hs.1)]
  exact le_min (traceOut_osc_bound g J h β κ K hk hK y hy A s hs)
    (traceOut_global_bound g J h β κ K hk hK y hy A s hs)

end
end IsingStability.Stopped.Weighted

/- IntegratedTelescope -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
  (hk : 0 ≤ κ) (hK : IsGKLS K) {T : ℝ} (hT : 0 ≤ T)
  (y : Survivors C S E) (hy : ∀ i, psd (y i)) (O : Block (Basis3 C S E))

def ExitCost (T : ℝ) (A : Block (Basis3 C S E)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ s ∈ Set.Icc 0 T, min (remainingOsc g J h β κ K T A s) (2 * ‖A‖) ≤ B

theorem global_exit_cost : ExitCost g J h β κ K T (pinchBall O) (2 * ‖O‖) :=
  ⟨by positivity, fun _ _ => (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (pack_read_norm_le O) (by norm_num))⟩

include hk hK in
theorem exit_cost_of_propagation (B : ℝ) (hb : 0 ≤ B)
    (hp : ∀ t ∈ Set.Icc 0 T,
      (∑ i, xOsc i (EntryFlow.flow (observableDual (cutGen g J h β κ K)) t (pinchBall O))) ≤ B) :
    ExitCost g J h β κ K T (pinchBall O) B := by
  refine ⟨hb, fun s hs => (min_le_left _ _).trans ?_⟩
  simp only [remainingOsc, flowDual_eq_exp _ (cutGen_gkls g J h β κ K hk hK)]
  exact hp _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

include hk hK hT in
theorem fluxAt_hasIntegral :
    HasTaggedIntegral T (fluxAt g J h β κ K y) (taggedIntegral T (fluxAt g J h β κ K y)) := by
  have hf := exit_mass_hasIntegral (pBall g J h β) (fun i => writeSpin i.val)
    (commonD g J h β κ K) (common_trace g J h β κ K hk hK) y hT
  exact (hf.integral_eq hT).symm ▸ hf

include hk hK hT hy in
theorem integrated_telescope {B : ℝ} (hb : ExitCost g J h β κ K T O B) :
    ‖traceEnd g J h β κ K T y O - traceLive g J h β κ K T y O‖ ≤
      (taggedIntegral T (fluxAt g J h β κ K y)).re * B := by
  refine integral_norm_flux hT (traceOut_hasIntegral g J h β κ K hk hK hT y O)
    (fluxAt_hasIntegral g J h β κ K hk hK hT y) B ?_
  intro s hs
  exact (traceOut_min_bound g J h β κ K hk hK y hy O s hs).trans
    (mul_le_mul_of_nonneg_left (hb.2 s hs) (fluxAt_nonneg g J h β κ K hk hK y hy hs.1))

include hk hK hT hy in
theorem live_osc_bound :
    ‖traceLive g J h β κ K T y (pinchBall O)‖ ≤
      ∑ i : C, discrepancyMass (.inl i) (blockFlow (survivorGen g J h β κ K) T y) *
        xOsc (.inl i) O := by
  have ht := survivor_pinch_bound _ (survivorFlow_pos g J h β κ K hk hK hT y hy) O
  rw [marginalGap_eq] at ht
  exact ht

end
end IsingStability.Stopped.Weighted

/- CenterTrace -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {C S E V : Type} [Fintype C] [Fintype S] [Fintype E] [Fintype V]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  {d : ℕ} {g : ShellGraph C S E} (G : SpeedGeometry g (2*d))
  (J h β κ : ℝ) (K : EndBlock (Spin E)) (T u : ℝ) (c : C)
  (η : Label C S) (ρ : Block (Spin E))

theorem flipResponse_initial (A : Block (Basis3 C S E)) :
    flipResponse (cutGen g J h β κ K) T c η ρ A =
      ‖traceEnd g J h β κ K T (initialBlocks c η ρ) A‖ := by
  rw [traceEnd, initialBlocks_first, initialBlocks_second]
  rfl

variable {ψ : C ⊕ S ↪ V} {s : Finset ℝ}

theorem mass_le_coreWeight
    (hm : SpeedMassBounds G ψ s J h β (commonOp g J h β κ K) T u c (initialBlocks c η ρ))
    (i : C) :
    survivalMu g J h β (commonOp g J h β κ K) T (initialBlocks c η ρ) (.inl i) ≤
      coreWeight d g.R T u (G.dist (.inl c) (.inl i)) := by
  have he := hm.point (.inl i)
  have hf := he.1.trans he.2.1
  unfold coreWeight
  split
  · exact le_min hf (hm.inner i ‹_›).1
  · exact hf

structure CenterTraceBounds : Prop where
  live : ∀ O : Block (Basis3 C S E),
    ‖traceLive g J h β κ K T (initialBlocks c η ρ) (pinchBall O)‖ ≤ liveBudget G T u c O
  exit : ∀ (O : Block (Basis3 C S E)) (B : ℝ), ExitCost g J h β κ K T (pinchBall O) B →
    ‖taggedIntegral T (traceOut g J h β κ K T (initialBlocks c η ρ) (pinchBall O))‖ ≤
      speedTerm d (g.R-1) T * B
  combined : ∀ (O : Block (Basis3 C S E)) (B : ℝ), ExitCost g J h β κ K T (pinchBall O) B →
    flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * B
  globalBound : ∀ O : Block (Basis3 C S E),
    flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * (2 * ‖O‖)

theorem center_trace_bounds (hk : 0 ≤ κ) (hK : IsGKLS K) (hT : 0 ≤ T) (hρ : psd ρ)
    (hm : SpeedMassBounds G ψ s J h β (commonOp g J h β κ K) T u c (initialBlocks c η ρ)) :
    CenterTraceBounds G J h β κ K T u c η ρ := by
  let y := initialBlocks c η ρ
  have hy := initialBlocks_pos c η ρ hρ
  have hl (O : Block (Basis3 C S E)) :
      ‖traceLive g J h β κ K T y (pinchBall O)‖ ≤ liveBudget G T u c O := by
    refine (live_osc_bound g J h β κ K hk hK hT y hy O).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_right (mass_le_coreWeight G J h β κ K T u c η ρ hm i)
      (xOsc_nonneg _ _)
  have he (O : Block (Basis3 C S E)) (B : ℝ) (hb : ExitCost g J h β κ K T (pinchBall O) B) :
      ‖traceEnd g J h β κ K T y (pinchBall O) - traceLive g J h β κ K T y (pinchBall O)‖ ≤
        speedTerm d (g.R-1) T * B :=
    (integrated_telescope g J h β κ K hk hK hT y hy (pinchBall O) hb).trans
      (mul_le_mul_of_nonneg_right (hm.loss.1.trans hm.loss.2.1) hb.1)
  have hc (O : Block (Basis3 C S E)) (B : ℝ) (hb : ExitCost g J h β κ K T (pinchBall O) B) :
      flipResponse (cutGen g J h β κ K) T c η ρ (pinchBall O) ≤
        liveBudget G T u c O + speedTerm d (g.R-1) T * B := by
    rw [flipResponse_initial]
    refine le_trans ?_ (add_le_add (hl O) (he O B hb))
    simpa only [add_sub_cancel] using norm_add_le (traceLive g J h β κ K T y (pinchBall O))
      (traceEnd g J h β κ K T y (pinchBall O) - traceLive g J h β κ K T y (pinchBall O))
  refine ⟨hl, ?_, hc, fun O => hc O _ (global_exit_cost g J h β κ K O)⟩
  intro O B hb
  rw [(traceOut_hasIntegral g J h β κ K hk hK hT y (pinchBall O)).integral_eq hT]
  exact he O B hb

end
end IsingStability.Stopped.Weighted

/- TorusTrace -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

theorem torus_center_trace_bounds {d L b : ℕ} (hd : 0 < d)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T)
    (η : Label (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R))
    (ρ : Block (Spin (ExteriorAt (torusDepth j) R))) (hρ : psd ρ)
    (htrace : matrixTrace _ ρ = 1) :
    let g := torusShell d L (by omega) j R
    let G := torusSpeedGeometry (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let c := centerCore j R hr
    CenterTraceBounds (g := g) G J h β κ B T (uTorus d b (by omega) J h β T) c η ρ := by
  have hm := torus_speed_mass_bounds hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT η ρ hρ htrace
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  exact center_trace_bounds (torusSpeedGeometry (by omega) j R) J h β κ _ T _
    (centerCore j R hr) η ρ hk hB hT hρ hm

end
end IsingStability.Stopped.Weighted

/-! ## BathOsc -/
/-! # Unequal transverse weights

The following results specialize the argument of CutPinch, Lemma42, CenterOscillation, TorusOscillation, GlobalCut, ChartStop
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- CutPinch -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

section General
variable {U W : Type} [DecidableEq U]

theorem siteOp_blockPinch [Fintype U] [Fintype W] (f : U × W ≃ U × W)
    (hf : ∀ i j, (f i).1 = (f j).1 ↔ i.1 = j.1)
    (spin : U × W → Bool) (ω : U × W → ℝ) (r : ℝ → ℝ) (κ : ℝ)
    (M : Block (U × W)) :
    siteOp f spin ω r κ (blockPinch M) = blockPinch (siteOp f spin ω r κ M) := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [siteOp_apply, blockPinch_apply, h, (hf i j).mpr h]
  · simp [siteOp_apply, blockPinch_apply, h, mt (hf i j).mp h]

end General

variable {C S E : Type} [DecidableEq C] [DecidableEq S] [DecidableEq E]

variable [Fintype C] [Fintype S] [Fintype E]
    (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))

theorem physicalSite_pinch (i : Vertex C S E) (M : Block (Basis3 C S E)) :
    physicalSite g J h β κ i (blockPinch M) = blockPinch (physicalSite g J h β κ i M) :=
  siteOp_blockPinch _ (physicalFlip_label_iff i) _ _ _ _ M

theorem cutGen_pinch (M : Block (Basis3 C S E)) :
    cutGen g J h β κ K (blockPinch M) = blockPinch (cutGen g J h β κ K M) := by
  rw [cutGen, coreTensor_onExterior]
  simp only [LinearMap.add_apply, sum_at, map_add, map_sum, physicalSite_pinch, ampGen_blockPinch]

theorem cutDual_pinch (hk : 0 ≤ κ) (hK : IsGKLS K) (t : ℝ) (A : Block (Basis3 C S E)) :
    flowDual (cutGen g J h β κ K) t (pinchBall A) =
      pinchBall (flowDual (cutGen g J h β κ K) t A) :=
  flowDual_blockPinch _ (cutGen_pinch g J h β κ K) (cutGen_gkls g J h β κ K hk hK) t A

end
end IsingStability.Stopped.Weighted

/- Lemma42 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section
variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  (g : ShellGraph C S E) (J h β κ : ℝ) (K : EndBlock (Spin E))
  (hk : 0 ≤ κ) (hK : IsGKLS K) (T : ℝ) (c : C)
  (O : Block (Basis3 C S E)) (hO : O.IsHermitian)

include hk hK in
theorem cutDual_pinched :
    blockPinch (flowDual (cutGen g J h β κ K) T (pinchBall O)) =
      flowDual (cutGen g J h β κ K) T (pinchBall O) := by
  rw [cutDual_pinch g J h β κ K hk hK]
  exact blockPinch_twice _

include hk hK hO in
theorem cut_common_max :
    CommonExteriorMax (cutGen g J h β κ K) T c (pinchBall O) :=
  common_exterior_max _ _ _ _ (cutGen_gkls g J h β κ K hk hK)
    (cutDual_pinched g J h β κ K hk hK T O)
    (flowDual_hermitian _ (cutGen_gkls g J h β κ K hk hK) T _ (blockPinch_hermitian hO))

end
end IsingStability.Stopped.Weighted

/- CenterOscillation -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {C S E : Type} [Fintype C] [Fintype S] [Fintype E]
  [DecidableEq C] [DecidableEq S] [DecidableEq E]
  {d : ℕ} {g : ShellGraph C S E} (G : SpeedGeometry g (2*d))
  (J h β κ : ℝ) (K : EndBlock (Spin E)) (T u : ℝ) (c : C) (O : Block (Basis3 C S E))

structure CenterOscillationBounds : Prop where
  weighted : ∀ B : ℝ, ExitCost g J h β κ K T (pinchBall O) B →
    xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * B
  globalBound :
    xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
      liveBudget G T u c O + speedTerm d (g.R-1) T * (2 * ‖O‖)
  uniform : ∀ B : ℝ, ExitCost g J h β κ K T (pinchBall O) B →
    xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
      (u + speedTheta d (halfLayer g.R) T) * (∑ i : C, xOsc (.inl i) O) +
        speedTheta d (g.R-1) T * B

theorem center_oscillation_bounds (hk : 0 ≤ κ) (hK : IsGKLS K) (hT : 0 ≤ T)
    (hu : 0 ≤ u) (hd : 0 < d) (hO : O.IsHermitian)
    (htrace : ∀ (η : Label C S) (v : Spin E → ℂ), bit (.inl c) η = false →
      matrixTrace _ (pureBlock v) = 1 → CenterTraceBounds G J h β κ K T u c η (pureBlock v)) :
    CenterOscillationBounds G J h β κ K T u c O := by
  have hm := cut_common_max g J h β κ K hk hK T c O hO
  have hw (B : ℝ) (hb : ExitCost g J h β κ K T (pinchBall O) B) :
      xOsc (.inl c) (EntryFlow.flow (observableDual (cutGen g J h β κ K)) T (pinchBall O)) ≤
        liveBudget G T u c O + speedTerm d (g.R-1) T * B := by
    rw [← flowDual_eq_exp _ (cutGen_gkls g J h β κ K hk hK)]
    exact hm.le_of_pure false _ fun η v hη hv => (htrace η v hη hv).combined O B hb
  refine ⟨hw, hw _ (global_exit_cost g J h β κ K O), ?_⟩
  intro B hb
  exact (hw B hb).trans (add_le_add (liveBudget_uniform G T u c O hT hu hd)
    (mul_le_mul_of_nonneg_right (speedTerm_le_theta _ _ _ hT) hb.1))

end
end IsingStability.Stopped.Weighted

/- TorusOscillation -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

theorem torus_center_oscillation {d L b : ℕ} (hd : 0 < d)
    (j : TorusSite d L) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T)
    (O : Block (Basis3 (CoreAt (torusDepth j) R) (LayersAt (torusDepth j) R)
      (ExteriorAt (torusDepth j) R))) (hO : O.IsHermitian) :
    let g := torusShell d L (by omega) j R
    let G := torusSpeedGeometry (by omega) j R
    let B := cutPerturbation (torusDepth j) R P K ε
    let c := centerCore j R hr
    CenterOscillationBounds (g := g) G J h β κ B T (uTorus d b (by omega) J h β T) c O := by
  intro g G B c
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  have hu := (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
  refine center_oscillation_bounds G J h β κ B T _ c O hk hB hT hu hd hO ?_
  intro η v _ hv
  exact torus_center_trace_bounds hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT
    η (pureBlock v) (pureBlock_psd v) hv

end
end IsingStability.Stopped.Weighted

/- GlobalCut -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

section Chart
variable {C S E V : Type} (e : Vertex C S E ≃ V)

variable [Fintype C] [Fintype S]

variable [Fintype E] [Fintype V]
  [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]

theorem chart_pinched_le (g : ShellGraph C S E) (J h β κ : ℝ) (B : EndBlock (Spin E))
    (hk : 0 ≤ κ) (hB : IsGKLS B) (t : ℝ) (O : Block (Spin V)) (i : C ⊕ S) :
    xOsc i (EntryFlow.flow (observableDual (cutGen g J h β κ B)) t
      (pinchBall (relabelBlock (ballChart e).symm O))) ≤
    fullQ (e (.inl i)) (chartEvolution e (cutGen g J h β κ B) t O) := by
  have hG := cutGen_gkls g J h β κ B hk hB
  refine le_trans ?_ (fullX_le_fullQ _ _)
  rw [chart_evolved_x, ← flowDual_eq_exp _ hG, ← flowDual_eq_exp _ hG,
    cutDual_pinch g J h β κ B hk hB]
  exact xOsc_pinch_le _ _

end Chart

end
end IsingStability.Stopped.Weighted

/- ChartStop -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {C S E V : Type} [Fintype C] [Fintype S] [Fintype E] [Fintype V]
  [DecidableEq C] [DecidableEq S] [DecidableEq E] [DecidableEq V]
  {d : ℕ} (e : Vertex C S E ≃ V) {g : ShellGraph C S E} (G : SpeedGeometry g (2*d))
  (J h β κ : ℝ) (D : EndBlock (Spin E)) (T u : ℝ) (c : C) (O : Block (Spin V))

theorem chart_stop_transfer (hk : 0 ≤ κ) (hD : IsGKLS D)
    (H : CenterOscillationBounds G J h β κ D T u c (relabelBlock (ballChart e).symm O)) :
    let F := chartEvolution e (cutGen g J h β κ D)
    let y := fullX (e (.inl (.inl c))) (F T (globalPinch e O))
    let a := liveBudget G T u c (relabelBlock (ballChart e).symm O)
    y ≤ a + speedTerm d (g.R-1) T * (2 * ‖O‖) ∧
    ∀ B : V → ℝ, (∀ i, 0 ≤ B i) →
      (∀ t ∈ Set.Icc 0 T, ∀ i : C ⊕ S, fullQ (e (.inl i)) (F t O) ≤ B (e (.inl i))) →
      y ≤ a + speedTerm d (g.R-1) T * ∑ i : C ⊕ S, B (e (.inl i)) := by
  dsimp only
  rw [chart_evolved_pinched_x]
  constructor
  · have hG := H.globalBound
    rw [relabelBlock_norm] at hG
    exact hG
  · intro B hB hp
    apply H.weighted
    apply exit_cost_of_propagation g J h β κ D hk hD _ _ (Finset.sum_nonneg fun _ _ => hB _)
    intro t ht
    exact Finset.sum_le_sum fun i _ => (chart_pinched_le e g J h β κ D hk hD t O i).trans
      (hp t ht i)

end
end IsingStability.Stopped.Weighted

/-! ## BathStop -/
/-! # Unequal transverse weights

The following results specialize the argument of TorusCutBound, Lemma41, CutPropagation, StoppedComparison
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- TorusCutBound -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L b : ℕ}

def torusCutFlow (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (j : TorusSite d L) (t : ℝ) (O : Block (Spin (TorusSite d L))) :=
  chartEvolution (depthChart (torusDepth j) R)
    (cutGen (torusShell d L hL j R) J h β κ (cutPerturbation (torusDepth j) R P K ε)) t O

theorem torus_site_stop (hd : 0 < d) (j : TorusSite d L) (R : ℕ)
    (hr : 4 ≤ R) (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b)
    (J h β κ ε : ℝ) {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
    (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian) :
    SiteStopBound (torusCutFlow (by omega) R J h β κ ε P K) j R T
      (uTorus d b (by omega) J h β T) O := by
  have hL : 3 ≤ L := by omega
  let e := depthChart (torusDepth j) R
  let D := cutPerturbation (torusDepth j) R P K ε
  let O' := relabelBlock (torusChart j R).symm O
  have hD := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  have H := torus_center_oscillation hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK
    T hT O' (relabelBlock_hermitian _ hO)
  have HH := chart_stop_transfer e (torusSpeedGeometry hL j R) J h β κ D T _
    (centerCore j R hr) O hk hD H
  constructor
  · rw [← torus_liveBudget_eq hL j R hr]
    exact HH.1
  · intro B hB hp
    rw [← torus_liveBudget_eq hL j R hr, ← chart_ball_sum j R B]
    apply HH.2 B hB
    intro t ht i
    apply hp t ht
    rw [mem_geoBall]
    cases i with
    | inl c => exact (Nat.le_add_right _ 2).trans c.property
    | inr s => exact s.property.2

end
end IsingStability.Stopped.Weighted

/- Lemma41 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L b : ℕ} (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R) (hl : 2*R+3 ≤ L)
  (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
  [∀ a, DecidablePred (P a)] (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)
  (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)

include hd hr hl hb hJ hβ hk he hK hT hO in
theorem torus_stopped_norm (o : TorusSite d L) :
    let F := torusCutFlow (by omega) R J h β κ ε P K
    let u := uTorus d b (by omega) J h β T
    let cost := ((L^d : ℕ) : ℝ) * (speedTerm d (R-1) T * (2 * ‖O‖))
    stoppedSum F R T O ≤ liveCoeff o R T u * totalX O + cost ∧
    stoppedSum F R T O ≤
      boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) * totalX O + cost := by
  intro F u cost
  have H := cross_sum_norm F R T u O o (fun j =>
    torus_site_stop hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO)
  have hu := (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
  exact ⟨H, H.trans (add_le_add (mul_le_mul_of_nonneg_right
    (liveCoeff_box o R T u hd hT hu) (totalX_nonneg O)) le_rfl)⟩

variable (w : A → ℝ) (H : ℝ) (hw : ∀ a, 0 ≤ w a) (hH : 0 ≤ H)
    (hload : WeightBound P w H)

include hd hr hl hb hJ hβ hk he hK hT hO hw hH hload in
theorem torus_stopped_comparison
    (hp : CommonPropagation (torusCutFlow (by omega) R J h β κ ε P K) R T O (propMatrix κ P w))
    (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (propRate d κ H) :=
  stopped_sum_bounds _ R T _ O o (fun j =>
    torus_site_stop hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO)
    (propMatrix κ P w) hd hT (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
    (propMatrix_nonneg κ P w hk hw) _ (propRate_nonneg d κ H hk hH)
    (propMatrix_column (by omega) κ P w H hk hw hload) hp

end
end IsingStability.Stopped.Weighted

/- CutPropagation -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]

theorem torus_cut_generator (j : TorusSite d L) :
    relabelOp (torusChart j R)
      (cutGen (torusShell d L hL j R) J h β κ (cutPerturbation (torusDepth j) R P K ε)) =
    familyGen J h β κ ε P K (outsideTerms j R P) := by
  rw [cutGen, familyGen, ← relabel_torus_sites hL j R, ← relabel_torus_perturbation j R P K ε,
    relabelOp, map_add]
  rfl

variable (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))

include hk he hK in
theorem torus_cut_evolution (j : TorusSite d L) (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    torusCutFlow hL R J h β κ ε P K j t O =
      EntryFlow.flow (observableDual (familyGen J h β κ ε P K (outsideTerms j R P))) t O := by
  have hB := cutPerturbation_gkls (torusDepth j) R P K ε he hK
  rw [← torus_cut_generator hL R]
  exact chartEvolution_eq_global (depthChart (torusDepth j) R) _
    (cutGen_gkls (torusShell d L hL j R) J h β κ _ hk hB) t O

include hk he he1 hK in
theorem cut_common_propagation (T : ℝ) (O : Block (Spin (TorusSite d L))) :
    CommonPropagation (torusCutFlow hL R J h β κ ε P K) R T O
      (propMatrix κ P (perturbWeight P K)) := by
  intro j t ht k _
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact family_pointwise J h β κ ε P K hk he he1 hK _ t ht.1 O k

include hk he he1 hK in
theorem cut_reduced_propagation (T : ℝ) (O : Block (Spin (TorusSite d L))) :
    CommonPropagation (torusCutFlow hL R J h β κ ε P K) R T O
      (reducedMatrix P (perturbWeight P K)) := by
  intro j t ht k _
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact reduced_pointwise J h β κ ε P K hk he he1 hK _ t ht.1 O k

end
end IsingStability.Stopped.Weighted

/- StoppedComparison -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L b : ℕ} (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
  (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
  (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload in
theorem physical_stopped_bounds (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (propRate d κ H) :=
  torus_stopped_comparison hd R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO
    (perturbWeight P K) H (perturbWeight_nonneg P K) hH hload
    (cut_common_propagation _ R J h β κ ε P K hk he he1 hK T O) o

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload in
theorem reduced_stopped_bounds (o : TorusSite d L) :
    StoppedSumBounds (torusCutFlow (by omega) R J h β κ ε P K) R T
      (uTorus d b (by omega) J h β T) O o (reducedRate d H) :=
  stopped_sum_bounds _ R T _ O o (fun j =>
    torus_site_stop hd j R hr hl hb J h β κ ε P K hJ hβ hk he hK T hT O hO)
    (reducedMatrix P (perturbWeight P K)) hd hT (uTorus_mem d b (by omega) J h β T hJ hβ hT).1
    (reducedMatrix_nonneg P _ (perturbWeight_nonneg P K)) _ (reducedRate_nonneg d H hH)
    (reducedMatrix_column (by omega) P _ H hload)
    (cut_reduced_propagation _ R J h β κ ε P K hk he he1 hK T O)

end
end IsingStability.Stopped.Weighted

/-! ## BathCoherence -/
/-! # Unequal transverse weights

The following results specialize the argument of ZPinch, Lemma36
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- ZPinch -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

section Spin
variable {V : Type} [Fintype V] [DecidableEq V]

end Spin

variable {d L : ℕ} (j : TorusSite d L) (R : ℕ)

variable (hL : 3 ≤ L) (J h β κ ε : ℝ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))

include hk he hK in
theorem torusPinch_comm (t : ℝ) (O : Block (Spin (TorusSite d L))) :
    torusCutFlow hL R J h β κ ε P K j t (torusPinch j R O) =
      torusPinch j R (torusCutFlow hL R J h β κ ε P K j t O) := by
  simp only [torus_cut_evolution hL R J h β κ ε P K hk he hK, torusPinch_eq_spinPinch,
    ← flowLinear_apply]
  refine spinPinch_comm _ _ (fun i hi => ?_) O
  exact family_Z_comm J h β κ ε P K _ hK i (fun a ha => (mem_outsideTerms j R P a).mp ha i hi) t

end
end IsingStability.Stopped.Weighted

/- Lemma36 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ) {A : Type} [Fintype A]
    (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
    [∀ a, DecidablePred (P a)] (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

include hJ hβ hk he hK hT

theorem torusCut_Z_decay (j i : TorusSite d L) (hi : i ∈ geoBall j R) :
    fullZ i (torusCutFlow hL R J h β κ ε P K j T O) ≤
      Real.exp (-(dephasingRate d J h β κ) * T) * fullZ i O := by
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact dephasing_site J h β κ ε P K _ hL hJ hβ hk he hK i
    (fun a ha => (mem_outsideTerms j R P a).mp ha i hi) T hT O

theorem discard_ball_coherences (j : TorusSite d L) :
    torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O) =
      torusPinch j R (torusCutFlow hL R J h β κ ε P K j T O) ∧
    fullX j (torusCutFlow hL R J h β κ ε P K j T O) ≤
      fullX j (torusCutFlow hL R J h β κ ε P K j T (torusPinch j R O)) +
      Real.exp (-(dephasingRate d J h β κ) * T) * ∑ i ∈ geoBall j R, fullZ i O := by
  have hc := torusPinch_comm j R hL J h β κ ε P K hk he hK T O
  refine ⟨hc, ?_⟩
  rw [hc, torusPinch_eq_spinPinch, Finset.mul_sum]
  exact (spinPinch_X _ _ _).trans (add_le_add le_rfl (Finset.sum_le_sum
    (torusCut_Z_decay hL R J h β κ ε P K hJ hβ hk he hK T hT O j)))

theorem discard_ball_coherences_sum (o : TorusSite d L) :
    (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) ≤
      stoppedSum (torusCutFlow hL R J h β κ ε P K) R T O +
      ((geoBall o R).card : ℝ) * Real.exp (-(dephasingRate d J h β κ) * T) * totalZ O := by
  refine (Finset.sum_le_sum fun j _ =>
    (discard_ball_coherences hL R J h β κ ε P K hJ hβ hk he hK T hT O j).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, geoBall_sum_card o, mul_left_comm, ← mul_assoc]
  exact le_rfl

theorem discard_ball_coherences_box :
    (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) ≤
      stoppedSum (torusCutFlow hL R J h β κ ε P K) R T O +
      boxVol d R * Real.exp (-(dephasingRate d J h β κ) * T) * totalZ O := by
  let o : TorusSite d L := fun _ => ⟨0, by omega⟩
  refine (discard_ball_coherences_sum hL R J h β κ ε P K hJ hβ hk he hK T hT O o).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (geoBall_le_box o R) (Real.exp_pos _).le) (totalZ_nonneg O))

end
end IsingStability.Stopped.Weighted

/-! ## BathSwitch -/
/-! # Unequal transverse weights

The following results specialize the argument of SwitchSource, SwitchEstimate, Proposition35
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- SwitchSource -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))

include he hK in
theorem switch_one_source [DecidableEq A] (s : Finset A) (Y : Block (Spin (TorusSite d L))) :
    2 * ‖observableDual (familyGen J h β κ ε P K Finset.univ) Y -
      observableDual (familyGen J h β κ ε P K s) Y‖ ≤
      ε * ∑ a ∈ Finset.univ \ s,
        perturbWeight P K a * ∑ l ∈ Finset.univ.filter (P a), fullQ l Y := by
  simp only [familyGen, dual_add, dual_smul, LinearMap.add_apply, LinearMap.smul_apply,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he,
    dual_sum, sum_at]
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ s), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ he
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (mul_le_mul_of_nonneg_left (perturb_local_bound (P a) (K a) (hK a) Y)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold perturbWeight
  exact le_of_eq (by ring)

include he hK in
theorem switch_source_load (Y : Block (Spin (TorusSite d L))) :
    switchSource (familyGen J h β κ ε P K Finset.univ)
        (fun j => familyGen J h β κ ε P K (outsideTerms j R P)) Y ≤
      ε * ∑ l, switchLoad R P (perturbWeight P K) l * fullQ l Y := by
  classical
  rw [← switch_count, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    switch_one_source J h β κ ε P K he hK (outsideTerms j R P) Y

include he hK in
theorem switch_source_uniform (C : ℝ) (hc : ∀ l, switchLoad R P (perturbWeight P K) l ≤ C)
    (Y : Block (Spin (TorusSite d L))) :
    switchSource (familyGen J h β κ ε P K Finset.univ)
        (fun j => familyGen J h β κ ε P K (outsideTerms j R P)) Y ≤
      ε * C * totalQ Y := by
  refine (switch_source_load R J h β κ ε P K he hK Y).trans ?_
  rw [mul_assoc, totalQ, Finset.mul_sum _ _ C]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (hc l) (fullQ_nonneg l Y)) he

end
end IsingStability.Stopped.Weighted

/- SwitchEstimate -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L : ℕ} (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
  (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))

include hk he hK hT in
theorem switchCost_torus (m : ℝ) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) t O) ≤
      Real.exp (m*t) * totalQ O)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ l, switchLoad R P (perturbWeight P K) l ≤ C) :
    switchCost (familyGen J h β κ ε P K Finset.univ)
      (fun j => familyGen J h β κ ε P K (outsideTerms j R P)) O T ≤
      ε * C * expBudget m T * totalQ O := by
  refine switchCost_bound _ _
    (fun j => familyGen_gkls J h β κ ε P K (outsideTerms j R P) hk he hK)
    O m (ε*C) (totalQ O) hm ?_ T hT
  intro t ht
  refine (switch_source_uniform R J h β κ ε P K he hK C hc _).trans ?_
  rw [mul_assoc (ε*C)]
  exact mul_le_mul_of_nonneg_left (hp t ht) (mul_nonneg he hC)

end
end IsingStability.Stopped.Weighted

/- Proposition35 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L : ℕ} (hL : 3 ≤ L) (R : ℕ) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hK : ∀ a, IsGKLS (K a))
  (T : ℝ) (hT : 0 ≤ T) (O : Block (Spin (TorusSite d L)))
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)

include hk he hK hT in
theorem switching_by_load (m : ℝ) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) t O) ≤
      Real.exp (m*t) * totalQ O)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ l, switchLoad R P (perturbWeight P K) l ≤ C) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * C * expBudget m T * totalQ O := by
  refine le_trans ?_ (add_le_add le_rfl
    (switchCost_torus R J h β κ ε P K hk he hK T hT O m hm hp C hC hc))
  rw [switchCost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [torus_cut_evolution hL R J h β κ ε P K hk he hK]
  exact fullX_change j _ _

include hk he hK hT hH hload in
theorem switching_by_volume (m : ℝ) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) t O) ≤
      Real.exp (m*t) * totalQ O)
    (V : ℝ) (hV : 0 ≤ V) (hv : ∀ k : TorusSite d L, ((geoBall k R).card : ℝ) ≤ V) :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * V * expBudget m T * totalQ O := by
  rw [mul_assoc ε H V]
  exact switching_by_load hL R J h β κ ε P K hk he hK T hT O m hm hp
    (H*V) (mul_nonneg hH hV) (fun l =>
      (switchLoad_le R P _ (perturbWeight_nonneg P K) V hv l).trans
        (mul_le_mul_of_nonneg_right (hload l) hV))

include hk he he1 hK hT hH hload in

theorem switching_improved :
    totalX (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (∑ j, fullX j (torusCutFlow hL R J h β κ ε P K j T O)) +
      ε * H * boxVol d R * expBudget (reducedRate d H) T * totalQ O :=
  switching_by_volume hL R J h β κ ε P K hk he hK T hT O H hH hload
    _ (reducedRate_pos d H hH)
    (fun t ht => (reduced_propagation_bound J h β κ ε P K hk he he1 hK
      hL H hH hload Finset.univ).total t ht O)
    _ (boxVol_pos d R).le (fun k => geoBall_le_box k R)

end
end IsingStability.Stopped.Weighted

/-! ## BathStep -/
/-! # Unequal transverse weights

The following results specialize the argument of OneStep, OneStepHalf, OneStepV2
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- OneStep -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L b : ℕ}

variable (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
  (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
  (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 0 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload

theorem one_step_box [Damped κ] :
    let α := dephasingRate d J h β κ
    let m := reducedRate d H
    let u := uTorus d b (by omega) J h β T
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (max (boxVol d (R-2) * (u + speedTheta d (halfLayer R) T))
           ((boxVol d R+1) * Real.exp (-α*T)) +
        boxVol d R * Real.exp (m*T) * speedTheta d (R-1) T +
        ε * H * (boxVol d R * expBudget m T + dampedBudget α m T)) * totalQ O := by
  intro α m u
  rw [mul_add (ε * H), ← mul_assoc (ε * H)]
  exact combine_oscillations O _ _ _ _ _ _ _ _ _
    (switching_improved (by omega) R J h β κ ε P K hk he he1 hK T hT O H hH hload)
    (discard_ball_coherences_box (by omega) R J h β κ ε P K hJ hβ hk he hK T hT O)
    (reduced_stopped_bounds hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
      H hH hload (fun _ => ⟨0, by omega⟩)).core
    (dephasing_explicit J h β κ ε P K (by omega) hJ hβ hk he hK H hH hload T hT O he1 Finset.univ)

end
end IsingStability.Stopped.Weighted

/- OneStepHalf -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d L b : ℕ} (hd : 0 < d) (R : ℕ) (hr : 4 ≤ R)
  (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
  {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
  (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
  (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) (he : 0 ≤ ε) (he1 : ε ≤ 1)
  (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 1 ≤ T)
  (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
  (H : ℝ) (hH : 0 ≤ H) (hload : WeightBound P (perturbWeight P K) H)
  (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ))

include hd hr hl hb hJ hβ hk he he1 hK hT hO hH hload hshort

theorem one_step_half_of_budget [Damped κ]
    (htest : max (boxVol d (R-2) * uTorus d b (by omega) J h β T)
      ((boxVol d R + 1) * Real.exp (-dephasingRate d J h β κ*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4)
    (hε : H = 0 ∨ ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O := by
  have hc := one_step_box hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T
    (zero_le_one.trans hT) O hO H hH hload
  have hp := (reduced_max_path_bound d R H T _ _ hH hT hshort).trans htest
  have hq := one_step_perturb_quarter d R H _ T ε hH (dephasingRate_pos d J h β κ hk)
    (zero_lt_one.trans_le hT) hε
  exact hc.trans (mul_le_mul_of_nonneg_right ((add_le_add hp hq).trans (by norm_num))
    (totalQ_nonneg O))

theorem one_step_half_max [Damped κ]
    (htest : max (boxVol d (R-2) * uTorus d b (by omega) J h β T)
      ((boxVol d R + 1) * Real.exp (-dephasingRate d J h β κ*T)) +
      boxVol d R * Real.exp (-T) ≤ 1/4)
    (hε : ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O :=
  one_step_half_of_budget hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH hload hshort htest (.inr hε)

theorem one_step_half [Damped κ]
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4)
    (hε : ε ≤ 1 / (4 * H * (boxVol d R * expBudget (reducedRate d H) T +
      dampedBudget (dephasingRate d J h β κ) (reducedRate d H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O :=
  one_step_half_max hd R hr hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH hload hshort (reduced_max_test_of_sum d R T _ _
      (uTorus_mem d b (by omega) J h β T hJ hβ (zero_le_one.trans hT)).1 htest) hε

end
end IsingStability.Stopped.Weighted

/- OneStepV2 -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem one_step_half_v2 {d L b : ℕ} (hd : 0 < d) (R : ℕ)
    (hl : 2*R+3 ≤ L) (hb : 2*R+3 ≤ b) (J h β κ ε : ℝ)
    {A : Type} [Fintype A] (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)]
    (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ) [Damped κ] (he : 0 ≤ ε)
    (hK : ∀ a, IsGKLS (K a)) (T : ℝ) (hT : 1 ≤ T)
    (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian)
    (H : ℝ) (hH : 0 < H) (hload : WeightBound P (perturbWeight P K) H)
    (hr : (R : ℝ) = originalSlope d κ H * T)
    (htest : boxVol d R * (uTorus d b (by omega) J h β T + 6 * Real.exp (-T) +
      2 * Real.exp (-dephasingRate d J h β κ*T)) ≤ 1/4)
    (hε : ε ≤ min 1 (1 / (4 * H * (boxVol d R + 1) * expBudget (propRate d κ H) T))) :
    totalQ (EntryFlow.flow (observableDual (familyGen J h β κ ε P K Finset.univ)) T O) ≤
      (1/2) * totalQ O := by
  obtain ⟨h4,hs⟩ := original_radius d R κ H T hd hk hH.le hT hr
  obtain ⟨he1,het⟩ := le_min_iff.mp hε
  refine one_step_half hd R h4 hl hb J h β κ ε P K hJ hβ hk he he1 hK T hT O hO
    H hH.le hload hs ?_ (het.trans (one_step_threshold_lt d R κ H _ T hk hH
      (dephasingRate_pos d J h β κ hk) (zero_lt_one.trans_le hT)).le)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (boxVol_pos d R).le) htest
  linarith only [Real.exp_pos (-T)]

end
end IsingStability.Stopped.Weighted

/-! ## BathCollision -/
/-! # Exact collision set for opposite central spins

For opposite spins the two plus counts determine the resonant field.
Conversely, every allowed integer can be realized with two choices
of a neighbourhood, independently of the central spin.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

def Nonresonant (d : ℕ) (J h : ℝ) : Prop :=
  ∀ k : ℤ, |k| ≤ 2 * (d : ℤ) → h ≠ (k : ℝ) * J

variable {d L : ℕ} {J h : ℝ}

theorem torusLoss_collision_iff (hL : 3 ≤ L) (i : TorusSite d L)
    (σ τ : Spin (TorusSite d L)) (hne : σ i ≠ τ i) :
    torusLoss J h i σ = torusLoss J h i τ ↔
      h = ((2 * (d : ℤ) - plusCount (torusNbr i) σ -
        plusCount (torusNbr i) τ : ℤ) : ℝ) * J := by
  simp only [torusLoss, graphField, plusCount_spinSign, torusNbr_card hL,
    Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  cases hs : σ i <;> cases ht : τ i <;> simp [hs, ht] at hne
  all_goals simp only [isingLoss, Bool.false_eq_true, ↓reduceIte]
  all_goals constructor <;> intro he <;> linarith only [he]

theorem torusLoss_same_spin (hL : 3 ≤ L) (hn : Nonresonant d J h) (i : TorusSite d L)
    (σ τ : Spin (TorusSite d L)) (he : torusLoss J h i σ = torusLoss J h i τ) : σ i = τ i := by
  by_contra hne
  have hb (ρ : Spin (TorusSite d L)) : plusCount (torusNbr i) ρ ≤ 2*d :=
    (Finset.card_filter_le _ _).trans (torusNbr_card hL i).le
  refine hn _ ?_ ((torusLoss_collision_iff hL i σ τ hne).mp he)
  have hs := hb σ
  have ht := hb τ
  rw [abs_le]
  omega

theorem plusCount_with_spin {V : Type} [DecidableEq V] (S : Finset V) (i : V)
    (hi : i ∉ S) (b : Bool) {n : ℕ} (hn : n ≤ S.card) :
    ∃ σ : Spin V, σ i = b ∧ plusCount S σ = n := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hn
  let σ : Spin V := fun j => if j = i then b else decide (j ∈ T)
  have e : S.filter (fun j => σ j = true) = T := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi, show i ∉ T from fun h => hi (hT h)]
    · simp [σ, hj]
      exact fun h => hT h
  exact ⟨σ, by simp [σ], by rw [plusCount, e, hc]⟩

theorem torusLoss_collision (hL : 3 ≤ L) (hr : ¬ Nonresonant d J h) (i : TorusSite d L) :
    ∃ σ τ : Spin (TorusSite d L), σ i ≠ τ i ∧ torusLoss J h i σ = torusLoss J h i τ := by
  unfold Nonresonant at hr
  push Not at hr
  obtain ⟨k, hk, he⟩ := hr
  rw [abs_le] at hk
  let n := (2 * (d : ℤ) - k).toNat
  have hcard := torusNbr_card hL i
  obtain ⟨σ, hs, ha⟩ := plusCount_with_spin (torusNbr i) i (torusNbr_loopless hL i)
    true (n := min (2*d) n) (by omega)
  obtain ⟨τ, ht, hb⟩ := plusCount_with_spin (torusNbr i) i (torusNbr_loopless hL i)
    false (n := n - 2*d) (by unfold n; omega)
  have hne : σ i ≠ τ i := by simp [hs, ht]
  refine ⟨σ, τ, hne, (torusLoss_collision_iff hL i σ τ hne).mpr ?_⟩
  have heq : 2 * (d : ℤ) - plusCount (torusNbr i) σ - plusCount (torusNbr i) τ = k := by
    rw [ha, hb]
    unfold n
    omega
  rwa [heq]

end
end IsingStability.Stopped.Weighted

/-! ## BathDiagonal -/
/-! # Unequal transverse weights

The following results specialize the argument of DiagonalStrict, FullPinch, TorusGibbs, FixedPerturb, FixedVolume
to the weighted operator. All imported weight-independent lemmas are shared. -/
set_option autoImplicit false

/- DiagonalStrict -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

section General
variable {U : Type} [Fintype U] [DecidableEq U]

private theorem entry_left_derivative (D : EndBlock U) (hD : IsGKLS D)
    (A : Block U) (hA : ‖A‖ ≤ 1) (B : Block U)
    (hB : B = EntryFlow.flow (observableDual D) 1 A) (σ : U) (hσ : (B σ σ).re = 1) :
    0 ≤ (observableDual D B σ σ).re := by
  have hd : HasDerivAt (fun t => (EntryFlow.flow (observableDual D) t B σ σ).re)
      (observableDual D B σ σ).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (EntryFlow.deriv _ _ _ _)
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [eventually_mem_nhdsWithin,
    (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  rw [zero_add, entryFlow_at_zero, hσ, smul_eq_mul]
  refine mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt (show t < 0 from ht)))
    (sub_nonpos.mpr ?_)
  rw [hB, ← EntryFlow.add]
  exact (Complex.re_le_norm _).trans ((Matrix.norm_apply_le_l2_opNorm _ _ _).trans
    ((flow_contraction D hD _ (by linarith only [ht']) A).trans hA))

private theorem strict_of_extremes (B : Block U) (hn : ‖B‖ ≤ 1) (hb : B.IsHermitian)
    (hd : ∀ i j, i ≠ j → B i j = 0)
    (he : ∀ i, |(B i i).re| = 1 → ∀ j, (B j j).re = (B i i).re) :
    ∃ c : ℝ, ‖B - c • (1 : Block U)‖ < 1 := by
  have hr (i : U) : B i i = ((B i i).re : ℂ) :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (hb.apply i i))
  by_cases hm : ∃ i, |(B i i).re| = 1
  · obtain ⟨i, hi⟩ := hm
    have hc : B = (B i i).re • (1 : Block U) := by
      ext j k
      by_cases hj : j = k
      · subst k
        rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one, ← he i hi j]
        exact hr j
      · rw [hd j k hj, Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero]
    exact ⟨_, by rw [← hc, sub_self, norm_zero]; exact zero_lt_one⟩
  · refine ⟨0, ?_⟩
    have hb' : B = Matrix.diagonal (fun i => B i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
      · rw [hd i j hij, Matrix.diagonal_apply_ne _ hij]
    rw [zero_smul, sub_zero, hb', Matrix.l2_opNorm_diagonal, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [hr i, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_ne ((Complex.abs_re_le_norm _).trans
      ((Matrix.norm_apply_le_l2_opNorm B i i).trans hn)) (fun h => hm ⟨i,h⟩)

end General

variable {d L : ℕ} (J h β κ : ℝ)

theorem torus_diagonal_generator (B : Block (Spin (TorusSite d L))) (σ : Spin (TorusSite d L)) :
    (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i) B σ σ).re =
    ∑ i, isingRate β (torusLoss J h i σ) *
      ((B (fullFlip i σ) (fullFlip i σ)).re - (B σ σ).re) := by
  rw [dual_sum, sum_at, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusSiteGen_entry]
  simp only [one_smul, ↓reduceIte, zero_smul, sub_zero, Complex.sub_re,
    Complex.smul_re, smul_eq_mul]
  ring

theorem diagonal_maximum (hk : 0 ≤ κ)
    (A : Block (Spin (TorusSite d L))) (hA : ‖A‖ ≤ 1)
    (B : Block (Spin (TorusSite d L)))
    (hB : B = EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) 1 A)
    (σ : Spin (TorusSite d L)) (hσ : (B σ σ).re = 1) (τ : Spin (TorusSite d L)) :
    (B τ τ).re = 1 := by
  let D := ∑ i : TorusSite d L, torusSiteGen J h β κ i
  have hD : IsGKLS D := IsGKLS.sum _ _ (fun i _ => torusSiteGen_gkls J h β κ hk i)
  have hn : ‖B‖ ≤ 1 := by
    rw [hB]
    exact (flow_contraction D hD 1 zero_le_one A).trans hA
  have hflip (i : TorusSite d L) (x : Spin (TorusSite d L)) (hx : (B x x).re = 1) :
      (B (fullFlip i x) (fullFlip i x)).re = 1 := by
    have hg := entry_left_derivative D hD A hA B hB x hx
    unfold D at hg
    rw [torus_diagonal_generator, hx] at hg
    have hl (j : TorusSite d L) (_ : j ∈ Finset.univ) :
        isingRate β (torusLoss J h j x) *
          ((B (fullFlip j x) (fullFlip j x)).re - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (isingRate_pos _ _).le
        (sub_nonpos.mpr ((Complex.re_le_norm _).trans
          ((Matrix.norm_apply_le_l2_opNorm B _ _).trans hn)))
    have he := (Finset.sum_eq_zero_iff_of_nonpos hl).mp
      (le_antisymm (Finset.sum_nonpos hl) hg) i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (isingRate_pos _ _).ne')
  let f : Spin (TorusSite d L) → ℂ := fun x => if (B x x).re = 1 then 1 else 0
  have hf (i : TorusSite d L) (x : Spin (TorusSite d L)) : f (fullFlip i x) = f x := by
    have he : (B (fullFlip i x) (fullFlip i x)).re = 1 ↔ (B x x).re = 1 := by
      refine ⟨fun h' => ?_, hflip i x⟩
      simpa only [fullFlip_involutive i x] using hflip i _ h'
    simp only [f, he]
  have he := fullFlip_constant f hf τ σ
  simpa [f, hσ] using he

theorem diagonal_strict (hk : 0 ≤ κ)
    (A : Block (Spin (TorusSite d L))) (hA : ‖A‖ ≤ 1)
    (B : Block (Spin (TorusSite d L)))
    (hB : B = EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) 1 A)
    (hb : B.IsHermitian) (hd : ∀ i j, i ≠ j → B i j = 0) :
    ∃ c : ℝ, ‖B - c • (1 : Block (Spin (TorusSite d L)))‖ < 1 := by
  let D := ∑ i : TorusSite d L, torusSiteGen J h β κ i
  have hD : IsGKLS D := IsGKLS.sum _ _ (fun i _ => torusSiteGen_gkls J h β κ hk i)
  have hn : ‖B‖ ≤ 1 := by
    rw [hB]
    exact (flow_contraction D hD 1 zero_le_one A).trans hA
  refine strict_of_extremes B hn hb hd ?_
  intro i hi j
  rcases (abs_eq zero_le_one).mp hi with hp | hm
  · rw [hp]
    exact diagonal_maximum J h β κ hk A hA B hB i hp j
  · have he : -B = EntryFlow.flow (observableDual D) 1 (-A) := by
      rw [hB]
      exact (map_neg (flowLinear (observableDual D) 1) A).symm
    have hneg := diagonal_maximum J h β κ hk (-A) ((norm_neg A).le.trans hA) (-B) he i
      (by rw [Matrix.neg_apply, Complex.neg_re, hm, neg_neg]) j
    rw [Matrix.neg_apply, Complex.neg_re] at hneg
    exact (neg_eq_iff_eq_neg.mp hneg).trans hm.symm

end
end IsingStability.Stopped.Weighted

/- FullPinch -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

section Pinch
variable {V : Type} [Fintype V] [DecidableEq V] (A : Block (Spin V))

end Pinch

variable {d L : ℕ}

theorem zero_gen_gkls (J h β κ : ℝ) (hk : 0 ≤ κ) :
    IsGKLS (∑ i : TorusSite d L, torusSiteGen J h β κ i) :=
  .sum _ _ fun i _ => torusSiteGen_gkls J h β κ hk i

theorem zero_flow_diag (J h β κ : ℝ) (_hk : 0 ≤ κ) (t : ℝ)
    (A : Block (Spin (TorusSite d L))) (ha : ∀ i j, i ≠ j → A i j = 0) :
    ∀ i j, i ≠ j →
      EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) t A i j = 0 := by
  let D := observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)
  have hc (i : TorusSite d L) (O) : D (spinAd i true O) = spinAd i true (D O) := by
    simp only [D, dual_sum, sum_at, map_sum, torusSite_Z_comm]
  have he := spinPinch_comm Finset.univ (flowLinear D t) (fun i _ => flow_Z_comm D i (hc i) t) A
  rw [fullPinch_fix A ha] at he
  change ∀ i j, i ≠ j → flowLinear D t A i j = 0
  rw [he]
  exact fullPinch_diag _

theorem full_pinch_estimate (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) (t : ℝ) (ht : 0 ≤ t) (A : Block (Spin (TorusSite d L))) (ha : ‖A‖ ≤ 1) :
    let X := EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) t A
    ‖X - spinPinch Finset.univ X‖ ≤
      (Fintype.card (TorusSite d L) : ℝ) * Real.exp (-(dephasingRate d J h β κ) * t) := by
  intro X
  have hz (i : TorusSite d L) :
      fullZ i X ≤ Real.exp (-(dephasingRate d J h β κ) * t) * fullZ i A := by
    simpa only [familyGen, zero_smul, add_zero] using
      (dephasing_site J h β κ 0 (fun (_ : Empty) (_ : TorusSite d L) => False)
        (fun a => nomatch a) ∅ hl hJ hβ hk le_rfl (fun a => nomatch a) i
        (fun a => nomatch a) t ht A)
  refine (spinPinch_error Finset.univ X).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : TorusSite d L, Real.exp (-(dephasingRate d J h β κ) * t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_sub_le (spinAd i true A) A
      rw [spinAd_norm] at h
      have hb : fullZ i A ≤ 2 := h.trans (by linarith only [ha])
      have hu := (hz i).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
      linarith only [hu]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem small_time_factor (c α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ c * Real.exp (-α * T) ≤ δ := by
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c
  rw [mul_zero] at hlim
  obtain ⟨s,hs,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨s/α, div_pos hs hα, ?_⟩
  rw [neg_mul, mul_div_cancel₀ _ hα.ne']
  exact le_of_lt h

theorem full_pinch_approx (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hk : 0 ≤ κ) [Damped κ] (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ A : Block (Spin (TorusSite d L)), ‖A‖ ≤ 1 → A.IsHermitian →
      ∃ B : Block (Spin (TorusSite d L)), ‖B‖ ≤ 1 ∧ B.IsHermitian ∧
        (∀ i j, i ≠ j → B i j = 0) ∧
        ‖EntryFlow.flow (observableDual (∑ i : TorusSite d L, torusSiteGen J h β κ i)) T A - B‖ ≤ δ := by
  obtain ⟨T,hT,ht⟩ := small_time_factor (Fintype.card (TorusSite d L)) _
    δ (dephasingRate_pos d J h β κ hk) hδ
  have hg := zero_gen_gkls (d := d) (L := L) J h β κ hk
  refine ⟨T,hT,fun A hA ha => ⟨_, (fullPinch_norm _).trans
    ((flow_contraction _ hg T hT.le A).trans hA), fullPinch_hermitian _
    (observable_flow_hermitian _ hg T _ ha), fullPinch_diag _, ?_⟩⟩
  exact (full_pinch_estimate hl J h β κ hJ hβ hk T hT.le A hA).trans ht

end
end IsingStability.Stopped.Weighted

/- TorusGibbs -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
noncomputable section

variable {d L : ℕ}

open scoped ComplexOrder in
theorem gibbs_site (hl : 3 ≤ L) (J h β κ : ℝ) (hk : 0 ≤ κ) (i : TorusSite d L) :
    torusSiteGen J h β κ i (torusGibbs d L J h β) = 0 := by
  apply matrixTrace_separates
  intro O
  rw [matrixTrace_mul_comm, observableDual_trace _ (torusSiteGen_gkls J h β κ hk i),
    Matrix.mul_zero, map_zero]
  simp only [matrixTrace_apply, torusGibbs, Matrix.diagonal_mul, torusSiteGen_entry,
    one_smul, ↓reduceIte, add_self_div_two, zero_smul, sub_zero, Complex.real_smul,
    mul_sub, ← mul_assoc, ← Complex.ofReal_mul, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr ?_
  have hs := (fullFlip i).sum_comp (fun σ =>
    ((gibbsProb J h β σ * isingRate β (torusLoss J h i σ) : ℝ) : ℂ) * O σ σ)
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans hs
  rw [gibbs_balance hl J h β i σ]

theorem gibbs_stationary (hl : 3 ≤ L) (J h β κ : ℝ) (hk : 0 ≤ κ) :
    StationaryState (∑ i : TorusSite d L, torusSiteGen J h β κ i) (torusGibbs d L J h β) := by
  refine (stationary_iff_generator _ _).mpr ⟨gibbs_state d L J h β, ?_⟩
  rw [sum_at]
  exact Finset.sum_eq_zero fun i _ => gibbs_site hl J h β κ hk i

end
end IsingStability.Stopped.Weighted

/- FixedPerturb -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section


variable {d L : ℕ} (J h β κ ε : ℝ) {A : Type} [Fintype A]
  (P : A → TorusSite d L → Prop) (K : ∀ a, EndBlock (Spin {x // P a x}))
  [∀ a, DecidablePred (P a)] (hk : 0 ≤ κ) (he : 0 ≤ ε) (hK : ∀ a, IsGKLS (K a))
  (H : ℝ) (hload : WeightBound P (perturbWeight P K) H)

include he hK hload in
theorem fixed_perturb_source (O : Block (Spin (TorusSite d L))) (ho : ‖O‖ ≤ 1) :
    ‖observableDual (familyGen J h β κ ε P K Finset.univ) O -
      observableDual (familyGen J h β κ ε P K ∅) O‖ ≤ ε * (((L^d : ℕ) : ℝ) * H) := by
  simp only [familyGen, dual_add, dual_smul, LinearMap.add_apply, LinearMap.smul_apply,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg he,
    dual_sum, sum_at]
  rw [Finset.sum_empty, sub_zero]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) he
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (perturbWeight_sum P K hK H hload)
  exact (inducedNorm_bound _ _).trans (mul_le_of_le_one_right (inducedNorm_nonneg _) ho)

variable (T : ℝ) (hT : 0 ≤ T)
include hk he hK hload hT

theorem fixed_perturb_norm (ρ : Block (Spin (TorusSite d L))) :
    traceNorm (EntryFlow.flow (familyGen J h β κ ε P K Finset.univ) T ρ -
      EntryFlow.flow (familyGen J h β κ ε P K ∅) T ρ) ≤
        ε * T * ((L^d : ℕ) : ℝ) * H * traceNorm ρ := by
  refine (switch_traceNorm_bound _ _ (familyGen_gkls J h β κ ε P K _ hk he hK)
    (familyGen_gkls J h β κ ε P K _ hk he hK) _
    (fixed_perturb_source J h β κ ε P K he hK H hload) T hT ρ).trans_eq ?_
  ring

end
end IsingStability.Stopped.Weighted

/- FixedVolume -/
namespace IsingStability.Stopped.Weighted
variable {p₀ : ℝ} [bath : Bath p₀]
open scoped Matrix.Norms.L2Operator
open Filter Topology
noncomputable section

variable {d L : ℕ} (hl : 3 ≤ L) (J h β κ : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (hk : 0 ≤ κ)

abbrev referenceGen (d L : ℕ) (J h β κ : ℝ) : EndBlock (Spin (TorusSite d L)) :=
  ∑ i : TorusSite d L, torusSiteGen J h β κ i

include hl hJ hβ hk

theorem reference_pair [Damped κ] (a : ℝ) (ha : 0 < a) :
    ∃ T : ℝ, 0 < T ∧ ∀ ρ σ, IsState ρ → IsState σ →
      traceNorm (EntryFlow.flow (referenceGen d L J h β κ) T ρ -
        EntryFlow.flow (referenceGen d L J h β κ) T σ) ≤ a := by
  have hg := zero_gen_gkls (d := d) (L := L) J h β κ hk
  refine diagonal_to_pair _ hg (zero_flow_diag J h β κ hk 1) ?_
    (full_pinch_approx hl J h β κ hJ hβ hk) a ha
  exact fun A ha' he hd => diagonal_strict J h β κ hk A ha' _ rfl
    (observable_flow_hermitian _ hg 1 A he) (zero_flow_diag J h β κ hk 1 A hd)

theorem reference_quarter [Damped κ] :
    ∃ T : ℝ, 0 < T ∧ ∀ Y : Block (Spin (TorusSite d L)),
      Y.IsHermitian → matrixTrace _ Y = 0 →
        traceNorm (EntryFlow.flow (referenceGen d L J h β κ) T Y) ≤ (1/4) * traceNorm Y := by
  obtain ⟨T,hT,hb⟩ := reference_pair (d := d) hl J h β κ hJ hβ hk (1/2) (by norm_num)
  refine ⟨T,hT,fun Y hy ht => ?_⟩
  have hq := traceless_pair_bound (flowLinear (referenceGen d L J h β κ) T)
    (1/2) hb Y hy ht
  rw [flowLinear_apply, show (1/2:ℝ)/2 = 1/4 by norm_num] at hq
  exact hq

theorem gibbs_convergence [Damped κ] :
    let D := referenceGen d L J h β κ
    let σ := torusGibbs d L J h β
    StationaryState D σ ∧ (∀ ρ, StationaryState D ρ → ρ = σ) ∧
      Tendsto (mixingDistance (flowLinear D) (replacement σ)) atTop (𝓝 0) := by
  intro D σ
  have hD : IsGKLS D := zero_gen_gkls J h β κ hk
  have hσ : StationaryState D σ := gibbs_stationary hl J h β κ hk
  obtain ⟨T,hT,hb⟩ := reference_pair (d := d) hl J h β κ hJ hβ hk 1 zero_lt_one
  have hm := mixing_from_trace_half D hD T hT hb
  refine ⟨hσ,?_,mixing_limit D hD (div_pos (Real.log_pos (by norm_num)) hT) hm σ hσ⟩
  obtain ⟨τ,_,hu,_⟩ := hm
  exact fun ρ hρ => (hu ρ hρ).trans (hu σ hσ).symm

end
end IsingStability.Stopped.Weighted

/-! ## BathResonance -/
/-! # The full generator detects the exact resonance set -/
set_option autoImplicit false
namespace IsingStability.Stopped.Weighted
noncomputable section

variable {p₀ : ℝ} [bath : Bath p₀] {d L : ℕ}
variable (J h β κ : ℝ)

theorem torusSiteGen_eq_balanced (hL : 3 ≤ L)
    (hp : bath.p = 1/2 ∨ Nonresonant d J h) (i : TorusSite d L) :
    torusSiteGen J h β κ i = IsingStability.Stopped.torusSiteGen J h β κ i := by
  apply LinearMap.ext
  intro M
  apply Matrix.ext
  intro x y
  rw [torusSiteGen, IsingStability.Stopped.torusSiteGen, siteOp_apply,
    IsingStability.Stopped.siteOp_apply]
  by_cases he : torusLoss J h i (fullFlip i x) = torusLoss J h i (fullFlip i y)
  · by_cases hs : fullFlip i x i = fullFlip i y i
    · simp only [he, hs, and_self, ↓reduceIte, one_smul]
    · have hp' := hp.resolve_right (fun hn => hs (torusLoss_same_spin hL hn i _ _ he))
      norm_num [he, hs, hp']
  · simp [he]

theorem referenceGen_eq_balanced (hL : 3 ≤ L)
    (hp : bath.p = 1/2 ∨ Nonresonant d J h) :
    referenceGen d L J h β κ = IsingStability.Stopped.referenceGen d L J h β κ :=
  Finset.sum_congr rfl fun i _ => torusSiteGen_eq_balanced J h β κ hL hp i

theorem familyGen_eq_balanced (hL : 3 ≤ L) (hp : bath.p = 1/2 ∨ Nonresonant d J h)
    (ε : ℝ) {A : Type} (P : A → TorusSite d L → Prop)
    (K : ∀ a, EndBlock (Spin {x // P a x})) [∀ a, DecidablePred (P a)] (s : Finset A) :
    familyGen J h β κ ε P K s = IsingStability.Stopped.familyGen J h β κ ε P K s :=
  congrArg (· + ε • ∑ a ∈ s, onSupport (P a) (K a))
    (referenceGen_eq_balanced J h β κ hL hp)

/-- The output row obtained by flipping i identifies a unique summand, even
    if many sites share the same Bohr frequency. -/
theorem collision_witness (i : TorusSite d L) (σ τ : Spin (TorusSite d L))
    (hs : σ i ≠ τ i) (he : torusLoss J h i σ = torusLoss J h i τ)
    (hp : bath.p ≠ 1/2) :
    referenceGen d L J h β κ ≠ IsingStability.Stopped.referenceGen d L J h β κ := by
  let M : Block (Spin (TorusSite d L)) := Matrix.of fun x _ => if x = σ then 1 else 0
  let x := fullFlip i σ
  let y := fullFlip i τ
  intro hg
  have hz := congrArg (fun G : EndBlock (Spin (TorusSite d L)) => G M x y) hg
  dsimp only [referenceGen, IsingStability.Stopped.referenceGen] at hz
  rw [sum_at, sum_at, Matrix.sum_apply, Matrix.sum_apply, ← sub_eq_zero,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hz
  · have hx : fullFlip i x = σ := fullFlip_involutive i σ
    have hy : fullFlip i y = τ := fullFlip_involutive i τ
    have ha : 2*bath.p-1 ≠ 0 := by intro h'; apply hp; linarith
    simp only [torusSiteGen, IsingStability.Stopped.torusSiteGen, siteOp_apply,
      IsingStability.Stopped.siteOp_apply, hx, hy, he, hs, false_and, ↓reduceIte,
      M, Matrix.of_apply, sub_sub_sub_cancel_right, sub_zero] at hz
    exact (smul_ne_zero ha (smul_ne_zero (isingRate_pos β _).ne' one_ne_zero)) hz
  · intro j _ hj
    have hne : fullFlip j x ≠ σ := by
      intro hf
      have := congrFun hf i
      simp [x, fullFlip, Ne.symm hj] at this
    simp [torusSiteGen, IsingStability.Stopped.torusSiteGen, siteOp_apply,
      IsingStability.Stopped.siteOp_apply, M, hne]
  · simp

theorem referenceGen_eq_balanced_iff (d : ℕ) (hL : 3 ≤ L) :
    referenceGen d L J h β κ = IsingStability.Stopped.referenceGen d L J h β κ ↔
      bath.p = 1/2 ∨ Nonresonant d J h := by
  refine ⟨fun he => or_iff_not_imp_left.mpr fun hp => ?_, referenceGen_eq_balanced J h β κ hL⟩
  by_contra hn
  let i : TorusSite d L := fun _ => ⟨0, by omega⟩
  obtain ⟨σ, τ, hs, hw⟩ := torusLoss_collision hL hn i
  exact collision_witness J h β κ i σ τ hs hw hp he

end
end IsingStability.Stopped.Weighted
