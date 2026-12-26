import FieldBallMetric

/-!
# Boundary sectors of a radius-one graph ball

For d ≥ 2, L ≥ 3 or d = 1, L ≥ 4 the only active site is the centre. The frozen field
at that site is the sum of all 2d boundary spins. After reversing the
second word, two boundary configurations have equal fields exactly when
their concatenation is balanced. This counts ordered pairs, including the
diagonal, without a choice of order on the neighbours.
-/

set_option autoImplicit false
namespace IsingStability.Stopped.Ball34
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def charge (τ : Spin V) : ℝ := ∑ i, spinSign (τ i)

def plusSet (V : Type) [Fintype V] [DecidableEq V] : Spin V ≃ Finset V where
  toFun τ := Finset.univ.filter (fun i => τ i = true)
  invFun S := fun i => decide (i ∈ S)
  left_inv τ := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

theorem charge_eq (τ : Spin V) :
    charge τ = 2*((plusSet V τ).card : ℝ) - Fintype.card V := by
  have he (i : V) : spinSign (τ i) = 2*(if τ i = true then (1:ℝ) else 0) - 1 := by
    cases e : τ i <;> norm_num [spinSign]
  unfold charge
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]
  rfl

theorem charge_multiplicity (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card {τ : Spin V // charge τ = 2*(k:ℝ) - Fintype.card V} =
      Nat.choose (Fintype.card V) k := by
  refine (Fintype.card_congr (Equiv.subtypeEquiv (plusSet V) ?_)).trans
    (Fintype.card_finset_len k)
  intro τ
  rw [charge_eq]
  constructor
  · intro h
    exact_mod_cast (show ((plusSet V τ).card : ℝ) = k by linarith only [h])
  · intro h
    rw [h]

def oppositeWord (V : Type) : Spin V × Spin V ≃ Spin (V ⊕ V) where
  toFun q := Sum.elim q.1 (fun i => !(q.2 i))
  invFun σ := (fun i => σ (.inl i),fun i => !(σ (.inr i)))
  left_inv q := by simp
  right_inv σ := by
    funext i
    cases i <;> simp

omit [DecidableEq V] in
theorem oppositeWord_charge (q : Spin V × Spin V) :
    charge (oppositeWord V q) = charge q.1 - charge q.2 := by
  have he (b : Bool) : spinSign (!b) = -spinSign b := by
    cases b <;> norm_num [spinSign]
  unfold charge
  rw [Fintype.sum_sum_type]
  simp [oppositeWord,he,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem balanced_count (V : Type) [Fintype V] [DecidableEq V] :
    Fintype.card {q : Spin V × Spin V // charge q.1 = charge q.2} =
      Nat.choose (Fintype.card V + Fintype.card V) (Fintype.card V) := by
  refine (Fintype.card_congr (Equiv.subtypeEquiv (oppositeWord V) ?_)).trans
    ((charge_multiplicity (V ⊕ V) (Fintype.card V)).trans ?_)
  · intro q
    rw [oppositeWord_charge,Fintype.card_sum,Nat.cast_add]
    constructor <;> intro h <;> linarith only [h]
  · rw [Fintype.card_sum]

variable {d L : ℕ} (o : TorusSite d L)

def properSize (d L : ℕ) : Prop := 0 < d ∧ 3 ≤ L ∧ (2 ≤ d ∨ 4 ≤ L)

theorem twice (hl : 4 ≤ L) (z : Fin L) (b : Bool) :
    coordDist z (coordMove (coordMove z b) b) = 2 := by
  have val_move (x : Fin L) :
      (coordMove x b).val = if b then (if x.val+1 < L then x.val+1 else 0)
        else (if x.val = 0 then L-1 else x.val-1) := by
    unfold coordMove
    split_ifs <;> rfl
  unfold coordDist coordGap
  rw [val_move,val_move]
  split_ifs <;> omega

theorem depth_one (hl : 3 ≤ L) (x : TorusSite d L) :
    torusDepth o x = 1 ↔ x ∈ torusNbr o := by
  constructor
  · intro hi
    have hne : x ≠ o := by rintro rfl; rw [torusDepth_self] at hi; omega
    obtain ⟨y,hy,hh⟩ := torusDepth_down hl o x hne
    have he : y = o := by
      by_contra h
      obtain ⟨_,_,hz⟩ := torusDepth_down hl o y h
      omega
    subst y
    exact (torusNbr_symm _ _).mp hy
  · intro hi
    have hne : x ≠ o := by rintro rfl; exact torusNbr_loopless hl _ hi
    obtain ⟨_,_,hh⟩ := torusDepth_down hl o x hne
    have hb := torusDepth_step o o x hi
    rw [torusDepth_self] at hb
    omega

theorem exterior (h : properSize d L) (x : TorusSite d L) (hx : torusDepth o x = 1) :
    ∃ y ∈ torusNbr x, torusDepth o y = 2 := by
  obtain ⟨_,hl,hd⟩ := h
  obtain ⟨i,hi,he⟩ := (mem_torusNbr o x).mp ((depth_one o hl x).mp hx)
  have step (j : Fin d) (b : Bool)
      (heq : coordDist (o j) (coordMove (x j) b) = coordDist (o j) (x j) + 1) :
      ∃ y ∈ torusNbr x, torusDepth o y = 2 := by
    let y := torusMove x (j,b)
    have hy : y j = coordMove (x j) b := Function.update_self _ _ _
    have h := torusDepth_cancel o x y j (fun _ hk => (Function.update_of_ne hk _ _).symm)
    rw [hy,heq] at h
    refine ⟨y,?_,by omega⟩
    rw [torusNbr_image hl]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (j,b))
  rcases hd with hd | hd
  · obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1,hd⟩,by intro e; have := congrArg Fin.val e; simp only at this; omega⟩
      · exact ⟨⟨0,by omega⟩,by intro e; have := congrArg Fin.val e; simp only at this; omega⟩
    apply step j true
    rw [he j hj]
    have hh := coordMove_edge hl (x j) true
    unfold coordEdge at hh
    unfold coordDist
    have hz : coordGap (x j) (x j) = 0 := by simp [coordGap]
    omega
  · have hd1 : coordDist (o i) (x i) = 1 := by
      unfold coordEdge at hi
      unfold coordDist
      omega
    obtain ⟨b,hb⟩ : ∃ b, x i = coordMove (o i) b := by
      rcases (coordEdge_iff hl _ _).mp hi with hb|hb
      · exact ⟨true,hb⟩
      · exact ⟨false,hb⟩
    apply step i b
    rw [hd1,hb,twice hd]

theorem centre (h : properSize d L) :
    activeSites (geoBall o 1) = {o} := by
  ext x
  rw [mem_activeSites,Finset.mem_singleton]
  constructor
  · intro hs
    by_contra hne
    have hx := (mem_geoBall o x 1).mp (hs (Finset.mem_insert_self _ _))
    obtain ⟨_,_,hh⟩ := torusDepth_down h.2.1 o x hne
    obtain ⟨y,hy,he⟩ := exterior o h x (by omega)
    have hh' := (mem_geoBall o y 1).mp (hs (Finset.mem_insert_of_mem hy))
    omega
  · rintro rfl y hy
    rw [mem_geoBall]
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [torusDepth_self]; decide
    · exact ((depth_one _ h.2.1 _).mpr hy).le

abbrev rim := geoBall o 1 \ activeSites (geoBall o 1)

theorem rim_eq (h : properSize d L) : rim o = torusNbr o := by
  ext x
  rw [rim,centre o h,Finset.mem_sdiff,mem_geoBall,Finset.mem_singleton,
    ← depth_one o h.2.1]
  constructor
  · rintro ⟨hx,hne⟩
    obtain ⟨_,_,hh⟩ := torusDepth_down h.2.1 o x hne
    omega
  · intro hx
    exact ⟨hx.le,by rintro rfl; rw [torusDepth_self] at hx; omega⟩

theorem rim_card (hs : properSize d L) : Fintype.card ↥(rim o) = 2*d := by
  rw [Fintype.card_coe,rim_eq o hs,torusNbr_card hs.2.1]

variable (p : Spin ↥(rim o) → Spin (TorusSite d L)) (hp : ∀ τ i, p τ i.val = τ i)

theorem const_inj (hs : properSize d L) {x y : ℝ} :
    (fun _ : ↥(activeSites (geoBall o 1)) => x) = (fun _ => y) ↔ x = y := by
  constructor
  · intro h
    exact congrFun h ⟨o,by rw [centre o hs]; exact Finset.mem_singleton_self o⟩
  · rintro rfl
    rfl

include hp in
theorem field (hs : properSize d L) (τ : Spin ↥(rim o)) :
    frozenField (activeSites (geoBall o 1)) (p τ) = fun _ => charge τ := by
  funext i
  have hi : i.val = o := Finset.mem_singleton.mp (centre o hs ▸ i.property)
  have he : torusNbr i.val ∩ rim o = rim o := by
    rw [hi,rim_eq o hs,Finset.inter_self]
  rw [frozenField_active]
  change (∑ j ∈ torusNbr i.val ∩ rim o, spinSign (p τ j)) = _
  rw [he,← Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ => congrArg spinSign (hp τ j)

def multiplicity (x : ℝ) : ℕ :=
  Fintype.card {τ : Spin ↥(rim o) //
    frozenField (activeSites (geoBall o 1)) (p τ) = fun _ => x}

include hp in
theorem layer (hs : properSize d L) (k : ℕ) :
    multiplicity o p (2*(k:ℝ) - ((2*d:ℕ):ℝ)) = Nat.choose (2*d) k := by
  unfold multiplicity
  refine (Fintype.card_congr (Equiv.subtypeEquivRight ?_)).trans
    ((charge_multiplicity ↥(rim o) k).trans ?_)
  · intro τ
    rw [field o p hp hs,const_inj o hs,rim_card o hs]
  · rw [rim_card o hs]

include hp in
theorem pairs_dimension (hs : properSize d L) :
    Fintype.card {q : Spin ↥(rim o) × Spin ↥(rim o) //
      frozenField (activeSites (geoBall o 1)) (p q.1) =
      frozenField (activeSites (geoBall o 1)) (p q.2)} =
    Nat.choose (4*d) (2*d) := by
  refine (Fintype.card_congr (Equiv.subtypeEquivRight ?_)).trans
    ((balanced_count ↥(rim o)).trans ?_)
  · intro q
    rw [field o p hp hs,field o p hp hs,const_inj o hs]
  · rw [rim_card o hs,show 2*d + 2*d = 4*d by omega]

section Plane

variable (x : TorusSite 2 L) (hl : 3 ≤ L)
    (P : Spin ↥(rim x) → Spin (TorusSite 2 L)) (hP : ∀ τ i, P τ i.val = τ i)

include hl in
theorem diagonal : Fintype.card (Spin ↥(rim x)) = 16 := by
  rw [Fintype.card_fun,Fintype.card_bool,rim_card x ⟨by decide,hl,.inl (by decide)⟩]
  decide

include hl hP in
theorem multiplicities :
    (multiplicity x P (-4),multiplicity x P (-2),multiplicity x P 0,
      multiplicity x P 2,multiplicity x P 4) = (1,4,6,4,1) := by
  have hv := layer x P hP ⟨by decide,hl,.inl (by decide)⟩
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have h4 := hv 4
  norm_num [Nat.choose] at h0 h1 h2 h3 h4
  rw [h0,h1,h2,h3,h4]

include hl hP in
theorem pairs :
    Fintype.card {q : Spin ↥(rim x) × Spin ↥(rim x) //
      frozenField (activeSites (geoBall x 1)) (P q.1) =
      frozenField (activeSites (geoBall x 1)) (P q.2)} = 70 := by
  exact (pairs_dimension x P hP ⟨by decide,hl,.inl (by decide)⟩).trans (by decide)

end Plane

end
end IsingStability.Stopped.Ball34
