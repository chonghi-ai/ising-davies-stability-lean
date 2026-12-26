import Plus31Ambient
import Plus31Mono
import Ghost27Free

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Light
noncomputable section

open SL
variable {d R t : ℕ}

def placeV (d : ℕ) (ht : t ≤ R) : ↥(phaseCube d t) → SL.Vertex d R := SL.incl d ht ∘ chart d t

theorem place_injective (d : ℕ) (ht : t ≤ R) : Function.Injective (placeV d ht) :=
  (incl_inj d ht).comp (chart d t).injective

theorem place_origin (d : ℕ) (ht : t ≤ R) : placeV d ht (phaseOrigin d t) = Minus.origin d R := by
  unfold placeV Minus.origin
  rw [Function.comp_apply,SL.incl]
  exact congrArg Option.some (Subtype.ext (phaseEmbed_center d t))

theorem bond_iff (i j : ↥(phaseCube d t)) :
    (i,j) ∈ directed (phaseCube d t) ↔ (chart d t i,chart d t j) ∈ bonds (cube d t) := by
  rw [directed,Finset.mem_filter,bonds_mem]
  simp only [Finset.mem_univ,true_and,chart_val,torusNbr_image (by omega : 3 ≤ 2*t+3),
    Finset.mem_image]
  exact ⟨fun ⟨k,hk⟩ => ⟨k,(phaseEmbed_move i k).symm.trans (congrArg phaseEmbed hk)⟩,
    fun ⟨k,hk⟩ => ⟨k,phaseEmbed_injective d t ((phaseEmbed_move i k).trans hk)⟩⟩

theorem bond_image (d t : ℕ) :
    (directed (phaseCube d t)).image (Prod.map (chart d t) (chart d t)) = bonds (cube d t) := by
  ext e
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,rfl⟩
    exact (bond_iff i j).mp h
  obtain ⟨i,h1⟩ := (chart d t).surjective e.1
  obtain ⟨j,h2⟩ := (chart d t).surjective e.2
  have he : (chart d t i,chart d t j) = e := Prod.ext h1 h2
  intro h
  exact ⟨(i,j),(bond_iff i j).mpr (he.symm ▸ h),he⟩

theorem free_proj (d : ℕ) (ht : t ≤ R) (K : ℝ) (x : Spin (SL.Vertex d R)) :
    logWt p0 q0 K (E d R t) x = field K (directed (phaseCube d t)) (x ∘ placeV d ht) := by
  rw [half_directed ht,directed_field ht,← bond_image,field,Finset.sum_image
    ((chart d t).injective.prodMap (chart d t).injective).injOn]
  rfl

theorem free_mean (d : ℕ) {R t : ℕ} (ht : t ≤ R) (K h : ℝ) :
    mean (Minus.energy p0 q0 K h (E d R t)) (Minus.obs d R) = free d t K h := by
  let e := placeV d ht
  let B := field K (directed (phaseCube d t))
  have he : Minus.energy p0 q0 K h (E d R t) =
    fun x => B (x ∘ e) + h * ∑ i, spinSign (x i) :=
      funext fun x => congrArg (· + _) (free_proj d ht K x)
  have ho : Minus.obs d R = fun x => mag (phaseOrigin d t) (x ∘ e) := by
    funext x
    simp only [Minus.obs,e,mag,Function.comp_apply,place_origin]
  rw [he,ho,ambient_mean (place_injective d ht) h B (mag _),free]
  simp only [B,Finset.mul_sum]
  rfl

end
end IsingStability.Stopped.Susc.Free.Light
