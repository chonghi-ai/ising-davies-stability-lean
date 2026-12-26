import Finite53
import FrozenMarkov

/-!
# Limiting tables with no finite parameter representation

If the first positive-neighbour probability stays below a fixed logistic
value, the common deficit bound places both parameters in a compact box.
Taking a closed union avoids any choice of subsequence at infinity.
-/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

theorem saturated54 {d : ℕ} {F : Set Model} {κ M : ℝ} {p : Table53 d}
    (hd : 0 < d) (u : UniformDephasing d κ F M) (hp : p ∈ tableClosure53 d F)
    (hn : ¬ ∃ k h : ℝ, (k,h) ∈ closure (imageKH F) ∧ p = table53 d k h) :
    resetFloor M ≤ p 0 ∧ ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1 := by
  let i : Fin (2*d+1) := ⟨1, by omega⟩
  have hcube := (tableClosure53_cube d F hp).2
  refine ⟨tableClosure53_floor u p hp, ?_⟩
  suffices hi : 1 ≤ p i by
    exact fun j hj => (hcube j).antisymm (hi.trans (tableClosure53_mono hp (show i ≤ j from hj)))
  by_contra! ht
  let q := -Real.log (1 - p i) / 2
  have hq : p i < isingProb 1 q := by
    have hpos : 0 < 1 - p i := sub_pos.mpr ht
    unfold isingProb isingRate
    rw [show -(1:ℝ) * (2*q) = Real.log (1 - p i) by unfold q; ring,
      Real.exp_log hpos, ← one_div, lt_div_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_pos hpos]
  let a := (M + q) / 2
  let b := q + 2 * (d : ℝ) * a
  let S := Set.Icc ((0,0) : ℝ × ℝ) (a,b) ∩ closure (imageKH F)
  let P := fun z : ℝ × ℝ => table53 d z.1 z.2
  have hc : IsCompact S := isCompact_Icc.inter_right isClosed_closure
  have hs : IsClosed (P '' S ∪ {r : Table53 d | isingProb 1 q ≤ r i}) :=
    (hc.image (table53_continuous d)).isClosed.union
      (isClosed_le continuous_const (continuous_apply _))
  have incl : tableClosure53 d F ⊆ P '' S ∪ {r : Table53 d | isingProb 1 q ≤ r i} := by
    apply closure_minimal _ hs
    rintro _ ⟨z,⟨m,hm,rfl⟩,rfl⟩
    have hz : (K m,H m) ∈ closure (imageKH F) := subset_closure ⟨m,hm,rfl⟩
    obtain ⟨hk,hh⟩ := finite_nonneg53 hz
    rcases lt_or_ge (H m + 2 * K m * ((1:ℝ) - d)) q with hlt|hge
    · have hdef := u.bound m hm
      unfold deficit at hdef
      have hK : K m ≤ a := by unfold a; linarith only [hdef,hlt]
      have hH : H m ≤ b := by
        unfold b
        linarith only [hlt, hk, mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)]
      exact Or.inl ⟨(K m,H m), ⟨⟨⟨hk,hh⟩,hK,hH⟩,hz⟩,rfl⟩
    · right
      change isingProb 1 q ≤ table53 d (K m) (H m) i
      apply isingProb_mono zero_le_one
      simpa only [i, Nat.cast_one] using hge
  rcases incl hp with ⟨⟨k,h⟩,hs',he⟩|hle
  · exact hn ⟨k,h,hs'.2,he.symm⟩
  · exact hq.not_ge hle

end
end IsingStability.Stopped.Family48

/-! An adjacent pair under the actual limiting heat-bath generator. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weights of a pair with zero, one or two plus spins are 3, 2 and 0. -/
def pairWeight54 (i j : V) (x : Spin V) : ℝ :=
  if x i then (if x j then 0 else 2) else (if x j then 2 else 3)

theorem pair_drift54 (q : V → Spin V → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ k x, δ ≤ q k x) (hu : ∀ k x, q k x ≤ 1)
    (i j : V) (hij : i ≠ j)
    (hi : ∀ x, x j = true → q i x = 1)
    (hj : ∀ x, x i = true → q j x = 1) (x : Spin V) :
    heatQ q (pairWeight54 i j) x + (δ/2) * pairWeight54 i j x ≤ 0 := by
  have he := (hf i x).trans (hu i x)
  rw [heatQ_apply, ← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset V)) ?_,
    Finset.sum_pair hij]
  · simp only [weigh, pairWeight54, Function.update_self, Function.update_of_ne hij,
      Function.update_of_ne hij.symm, smul_eq_mul]
    cases ei : x i <;> cases ej : x j
    · norm_num
      linarith only [hf i x, hf j x,hδ]
    · rw [hi x ej]
      norm_num
      linarith only [hf j x,he,hδ]
    · rw [hj x ei]
      norm_num
      linarith only [hf i x,he,hδ]
    · rw [hi x ej,hj x ei]
      norm_num
  · intro k _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [weigh, pairWeight54, Function.update_of_ne (Ne.symm hn.1),
      Function.update_of_ne (Ne.symm hn.2), smul_eq_mul]
    ring

/-- Integrate the generator inequality using positivity at nonnegative time. -/
theorem pair_decay54 (q : V → Spin V → ℝ)
    (hq : ∀ i x, q i x ∈ Set.Icc (0:ℝ) 1) (f : Spin V → ℝ) (c : ℝ)
    (hd : ∀ x, heatQ q f x + c * f x ≤ 0) (t : ℝ) (ht : 0 ≤ t) (z : Spin V) :
    evolveAt (heatQ q) t f z ≤ Real.exp (-c*t) * f z := by
  let g := heatQ q f + c • f
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ g ⟨z,Finset.mem_univ _⟩
  have hbound (s : ℝ) (hs : 0 ≤ s) : evolveAt (heatQ q) s g z ≤ 0 :=
    (heat_observable_bounds q hq s hs (g y) 0 g
      (fun x => ⟨hy x (Finset.mem_univ _),hd x⟩) z).2
  let a := fun s : ℝ => decayKernel c t s * evolveAt (heatQ q) s f z
  have ha (s : ℝ) : HasDerivAt a (decayKernel c t s * evolveAt (heatQ q) s g z) s := by
    have h := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Spin V => ℝ) z).hasFDerivAt.comp_hasDerivAt s
        (evolveAt_deriv_right (heatQ q) s f)
    apply ((decayKernel_deriv c t s).mul h).congr_deriv
    change c * decayKernel c t s * evolveAt (heatQ q) s f z +
      decayKernel c t s * evolveAt (heatQ q) s (heatQ q f) z = _
    simp only [g,evolveAt,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hm : AntitoneOn a (Set.Ici (0:ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
      (fun s _ => (ha s).continuousAt.continuousWithinAt)
      (fun s _ => (ha s).hasDerivWithinAt) ?_
    exact fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (hbound s (interior_subset hs))
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simpa only [a,decayKernel,sub_self,mul_zero,Real.exp_zero,one_mul,sub_zero,
    evolveAt_zero] using h

theorem pair_gap54 (q : V → Spin V → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : ∀ k x, δ ≤ q k x) (hu : ∀ k x, q k x ≤ 1)
    (i j : V) (hij : i ≠ j)
    (hi : ∀ x, x j = true → q i x = 1)
    (hj : ∀ x, x i = true → q j x = 1) (t : ℝ) (ht : 0 ≤ t) :
    heatGap q t i ≤ (3/2:ℝ) * Real.exp (-(δ/2)*t) := by
  have hq : ∀ k x, q k x ∈ Set.Icc (0:ℝ) 1 := fun k x => ⟨hδ.trans (hf k x),hu k x⟩
  have hp := (heat_observable_bounds q hq t ht (-1) 1 (spinObs i) (fun x => by
    cases h : x i <;> norm_num [spinObs,spinSign,h]) (fun _ => true)).2
  have hm := (heat_observable_bounds q hq t ht 1 4 (spinObs i + pairWeight54 i j)
    (fun x => by
      cases e : x i <;> cases h : x j <;> norm_num [spinObs,spinSign,pairWeight54,e,h])
        (fun _ => false)).1
  have he := pair_decay54 q hq _ _ (pair_drift54 q hδ hf hu i j hij hi hj) t ht
    (fun _ => false)
  rw [show pairWeight54 i j (fun _ => false) = 3 by rfl] at he
  simp only [heatGap,evolveAt,map_add,Pi.add_apply] at hp hm he ⊢
  linarith only [hp,hm,he]

variable {d b : ℕ}

theorem forced54 {p : Table53 d} (hs : ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1)
    (hb : 3 ≤ b) (i j : TorusSite d b) (hj : j ∈ torusNbr i)
    (x : Spin (TorusSite d b)) (hx : x j = true) : tableRule53 hb p i x = 1 :=
  hs _ (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hx⟩⟩)

theorem saturated_gap54 (hd : 0 < d) (hb : 3 ≤ b) {p : Table53 d} {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : δ ≤ p 0) (hu : p 0 ≤ 1)
    (hs : ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    tableGap53 d b hb t p ≤ (3/2:ℝ) * Real.exp (-(δ/2)*t) := by
  let i : TorusSite d b := fun _ => ⟨0,by omega⟩
  have hn : 0 < (torusNbr i).card := by rw [torusNbr_card hb]; omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hn
  have hne : i ≠ j := fun he => torusNbr_loopless hb i (he.symm ▸ hj)
  have hr (k : Fin (2*d+1)) : δ ≤ p k ∧ p k ≤ 1 := by
    by_cases hk : k = 0
    · subst k
      exact ⟨hf,hu⟩
    · rw [hs k (Nat.one_le_iff_ne_zero.mpr (fun h => hk (Fin.ext h)))]
      exact ⟨hf.trans hu,le_rfl⟩
  exact pair_gap54 (tableRule53 hb p) hδ
    (fun k x => (hr (plusIndex53 hb k x)).1) (fun k x => (hr (plusIndex53 hb k x)).2)
    i j hne (forced54 hs hb i j hj) (forced54 hs hb j i ((torusNbr_symm i j).mp hj)) t ht

theorem saturated_strict54 (hd : 0 < d) {κ M : ℝ} (hk : 0 ≤ κ)
    {p : Table53 d} (hf : resetFloor M ≤ p 0) (hu : p 0 ≤ 1)
    (hs : ∀ j : Fin (2*d+1), 1 ≤ j.val → p j = 1) (s : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ tableTest53 d (s*T) κ M T p < 1/4 := by
  let c := resetFloor M / 2
  let f := fun n : ℕ => (3/2:ℝ) * Real.exp (-c*n)
  have hc : 0 < c := half_pos (resetFloor_pos M)
  have hh : Tendsto (fun n => boxVol d (s*n) * f n) atTop (𝓝 0) := by
    simpa only [f, mul_left_comm (3/2:ℝ),mul_zero] using
      (exp_box_decay d s c hc).const_mul (3/2:ℝ)
  have hl := comparison_majorant_zero d s _ (commonRate_pos hk M) f hh
  obtain ⟨T,ht,hupp⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  have he := saturated_gap54 hd (b := 2*(s*T)+3) (by omega) (resetFloor_pos M).le
    hf hu hs T (Nat.cast_nonneg _)
  exact ⟨T,ht,(comparison_majorant_mono d s _ T he).trans_lt hupp⟩

end
end IsingStability.Stopped.Family48

/-!
# Finite tests and uniform stability

The open cover is indexed by positive integer times. Only the perturbation
threshold and the rate are minimized over the chosen finite subcover.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section

variable {d : ℕ} {κ M : ℝ} {F : Set Model}

/-- A finite menu of times covers the actual models, including negative fields. -/
theorem finite_subcover54 (B : ℝ) (hc : IsCompact (tableClosure53 d F))
    (hall : ∀ p ∈ tableClosure53 d F, ∃ T : ℕ, 1 ≤ T ∧
      tableTest53 d (originalSlope d κ B * T) κ M T p < 1/4) :
    ∃ S : Finset {T : ℕ // 1 ≤ T}, ∀ m ∈ F, ∃ t ∈ S,
      familyTest52 d (originalSlope d κ B * t.val) κ M t.val m < 1/4 := by
  let U := fun t : {T : ℕ // 1 ≤ T} =>
    {p | tableTest53 d (originalSlope d κ B * t.val) κ M t.val p < 1/4}
  have cover : tableClosure53 d F ⊆ ⋃ t, U t := by
    intro p hp
    obtain ⟨T,hT,ht⟩ := hall p hp
    exact Set.mem_iUnion.mpr ⟨⟨T,hT⟩,ht⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover U (fun _ => tableTest53_open _ _ _ _ _) cover
  refine ⟨S,?_⟩
  intro m hm
  have hp : table53 d (K m) (H m) ∈ tableClosure53 d F :=
    table53_mem_closure (subset_closure (show (K m,H m) ∈ imageKH F from ⟨m,hm,rfl⟩))
  obtain ⟨t,ht,hpass⟩ := Set.mem_iUnion₂.mp (hS hp)
  refine ⟨t,ht,?_⟩
  rw [← tableTest53_actual]
  exact hpass

/-- Both minima are positive and the perturbation endpoint is included.
The empty collection requires no model to pass a test. -/
theorem finite_threshold54 (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (B : ℝ) (hB : 0 < B) (S : Finset {T : ℕ // 1 ≤ T}) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ t ∈ S, ∀ m ∈ F,
      familyTest52 d (originalSlope d κ B * t.val) κ M t.val m < 1/4 →
      ∀ L : ℕ, 3 ≤ L → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        SizeEstimate d L m.J m.h m.β κ B ε c := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,1,one_pos,one_pos,fun t ht => (Finset.notMem_empty t ht).elim⟩
  | @insert t S _ ih =>
    obtain ⟨ε₁,c₁,he₁,hc₁,h₁⟩ := criterion52 hd hk u B hB t.val t.property _ rfl
    obtain ⟨ε₂,c₂,he₂,hc₂,h₂⟩ := ih
    refine ⟨min ε₁ ε₂,min c₁ c₂,lt_min he₁ he₂,lt_min hc₁ hc₂,?_⟩
    intro s hs m hm hpass L hL ε he hε
    have hn : (0:ℝ) ≤ 8 * ((L^d : ℕ) : ℝ) := by positivity
    rcases Finset.mem_insert.mp hs with rfl|hs
    · exact allPerturbations_mono d L m.J m.h m.β κ ε B hn le_rfl (min_le_left _ _)
        (h₁ m hm hpass L hL ε he (le_min_iff.mp hε).1)
    · exact allPerturbations_mono d L m.J m.h m.β κ ε B hn le_rfl (min_le_right _ _)
        (h₂ s hs m hm hpass L hL ε he (le_min_iff.mp hε).2)

/-- The budget precedes the common witnesses. Each model may use its own
member of the finite collection, with the same volume prefactor 8. -/
theorem stable_of_cover54 (hd : 0 < d) (hk : 0 ≤ κ) (u : UniformDephasing d κ F M)
    (hc : IsCompact (tableClosure53 d F))
    (hall : ∀ B : ℝ, 0 < B → ∀ p ∈ tableClosure53 d F, ∃ T : ℕ, 1 ≤ T ∧
      tableTest53 d (originalSlope d κ B * T) κ M T p < 1/4) :
    Stable d κ F := by
  intro B hB
  obtain ⟨S,hS⟩ := finite_subcover54 B hc (hall B hB)
  obtain ⟨ε₀,c,he,hc',hu⟩ := finite_threshold54 hd hk u B hB S
  refine ⟨ε₀,8,c,he,by norm_num,hc',?_⟩
  intro m hm
  obtain ⟨t,ht,hpass⟩ := hS m hm
  exact hu t ht m hm hpass

end
end IsingStability.Stopped.Family48

/-! The uniform sufficient condition with the actual extended critical point. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Family48
noncomputable section
open Susc.Free.SL

variable {d : ℕ} {κ : ℝ} {F : Set Model}

/-- An integer test for each point of the whole compact set. -/
theorem closed_tests54 (hd : 0 < d) (hk : 0 ≤ κ)
    (ha : Region d (criticalBeta d 1) F) :
    ∃ M : ℝ, UniformDephasing d κ F M ∧ IsCompact (tableClosure53 d F) ∧
      ∀ B : ℝ, 0 < B → ∀ p ∈ tableClosure53 d F, ∃ T : ℕ, 1 ≤ T ∧
        tableTest53 d (originalSlope d κ B * T) κ M T p < 1/4 := by
  obtain ⟨M,u,hc,hp,hfinite⟩ := finite_family53 hd hk ha
  refine ⟨M,u,hc,?_⟩
  intro B hB p hmem
  by_cases h : ∃ k y : ℝ, (k,y) ∈ closure (imageKH F) ∧ p = table53 d k y
  · obtain ⟨k,y,hz,rfl⟩ := h
    exact (hfinite B hB k y hz).2
  · obtain ⟨hf,hs⟩ := saturated54 hd u hmem h
    exact saturated_strict54 hd hk hf ((hp p hmem).1.2 0) hs (originalSlope d κ B)

/-- Theorem 1.2, A implies D. The common witnesses precede the model,
the side length and the perturbation, including its upper endpoint. -/
theorem stable_of_region54 (hd : 0 < d) (hk : 0 ≤ κ)
    (ha : Region d (criticalBeta d 1) F) : Stable d κ F := by
  obtain ⟨M,u,hc,hall⟩ := closed_tests54 hd hk ha
  exact stable_of_cover54 hd hk u hc hall

end
end IsingStability.Stopped.Family48
