import Dual28Trail
import Dual28Valid

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.Pei
noncomputable section
variable {A : Finset Bond} {n : ℕ} {x : PhaseSite 2 → Bool}

theorem axis_cross (hw : Wall x A) {a b : ℤ} (hle : a ≤ b)
    (h : x (pt a 0) ≠ x (pt b 0)) :
    ∃ i : ℤ, a ≤ i ∧ i < b ∧ (pt i 0,0) ∈ A := by
  generalize hk : (b-a).toNat = k
  induction k generalizing b with
  | zero =>
    have hb : b = a := by omega
    exact (h (hb ▸ rfl)).elim
  | succ k ih =>
    by_cases hm : x (pt (b-1) 0) = x (pt b 0)
    · obtain ⟨i,hi,hb,he⟩ := ih (b := b-1) (by omega) (fun he => h (he.trans hm)) (by omega)
      exact ⟨i,hi,by omega,he⟩
    refine ⟨b-1,by omega,by omega,(hw _).mp ?_⟩
    rw [tip_h,sub_add_cancel]
    exact hm

theorem right_cross (hx : ∀ z, z ∉ cube 2 n → x z = true)
    (ho : x 0 = false) (hw : Wall x A) :
    ∃ i : ℤ, 0 ≤ i ∧ arc (i,0) (true,false) ∈ A := by
  have hh := hx (pt (n+1) 0) (by rw [pt_cube]; simp [abs_le])
  have he : x (pt 0 0) ≠ x (pt (n+1) 0) := by
    rw [show pt 0 0 = 0 from pt_repr 0,ho,hh]
    decide
  obtain ⟨i,hi,_,hg⟩ := axis_cross hw (by omega) he
  exact ⟨i,hi,hg⟩

theorem left_cross (hx : ∀ z, z ∉ cube 2 n → x z = true)
    (ho : x 0 = false) (hw : Wall x A) :
    ∃ e ∈ A, e.1 0 < 0 := by
  have hh := hx (pt (-(n:ℤ)-1) 0) (by rw [pt_cube]; simp only [abs_le]; omega)
  have he : x (pt (-(n:ℤ)-1) 0) ≠ x (pt 0 0) := by
    rw [show pt 0 0 = 0 from pt_repr 0,ho,hh]
    decide
  obtain ⟨i,_,hi,hg⟩ := axis_cross hw (by omega) he
  exact ⟨_,hg,hi⟩

theorem x_reach (c : Cell) (w : List Dir) (e : Bond) (he : e ∈ draw c w) :
    c.1 ≤ e.1 0 + w.length := by
  induction w generalizing c with
  | nil => simp [draw] at he
  | cons d w ih =>
    rw [draw,Finset.mem_insert] at he
    rw [List.length_cons]
    rcases he with rfl | hh
    · have h := arc_x c d
      omega
    have h := ih _ hh
    have h' := next_x c d
    omega

open Classical in
theorem enclosed_candidate (hx : ∀ z, z ∉ cube 2 n → x z = true)
    (ho : x 0 = false) {i : ℤ} (hi : 0 ≤ i) {w : List Dir}
    (hw : Wall x (draw (i,0) w)) (hc : (draw (i,0) w).card = w.length) :
    draw (i,0) w ∈ Candidates n w.length := by
  obtain ⟨e,he,hj⟩ := left_cross hx ho hw
  have hr : i ≤ e.1 0 + w.length := x_reach (i,0) w e he
  rw [Candidates,Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨(⟨i.toNat,by omega⟩,w.get),Finset.mem_univ _,?_⟩,
    hc,x,hx,hw⟩
  simp [encode,List.ofFn_get,Int.toNat_of_nonneg hi]


/-- Repeatedly remove a closed trail crossing the right ray. A trail need not
enclose the origin. In the latter case both its endpoints on any crossed
primal edge have different paints, so removing it leaves a smaller wall. -/
theorem detect_aux (hx : ∀ z, z ∉ cube 2 n → x z = true)
    (ho : x 0 = false) (hw : Wall x A) {m : ℕ} (hm : A.card ≤ m) :
    ∃ k, 0 < k ∧ ∃ B ∈ Candidates n k, B ⊆ A := by
  induction m generalizing A x with
  | zero =>
    obtain ⟨i,_,he⟩ := right_cross hx ho hw
    have h : 0 < A.card := Finset.card_pos.mpr ⟨_,he⟩
    omega
  | succ m ih =>
    obtain ⟨i,hi,he⟩ := right_cross hx ho hw
    obtain ⟨w,hl,hs,hc,_,ht⟩ := closed_trail (wall_closed hw) he
    have hg : Touched n (draw (i,0) w) :=
      fun e h => touched_of_diff hx ((hw e).mpr (hs h))
    obtain ⟨y,hy,hv⟩ := closed_valid hg ht
    cases h0 : y 0 with
    | false =>
      exact ⟨w.length,hl,_,enclosed_candidate hy h0 hi hv hc,hs⟩
    | true =>
      have hnon := Finset.card_pos.mp (hl.trans_eq hc.symm)
      have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hs hnon)
      have hr := wall_resid hw hv hs
      have hxr (z : PhaseSite 2) (hz : z ∉ cube 2 n) : (!(x z ^^ y z)) = true := by
        rw [hx z hz,hy z hz]
        rfl
      obtain ⟨k,hk,B,hB,hsB⟩ := ih hxr (by rw [ho,h0]; rfl) hr (by omega)
      exact ⟨k,hk,B,hB,hsB.trans Finset.sdiff_subset⟩

theorem detect (n : ℕ) (x : PhaseSite 2 → Bool)
    (hx : ∀ z, z ∉ cube 2 n → x z = true) (ho : x 0 = false) :
    ∃ k, 0 < k ∧ ∃ A ∈ Candidates n k, ∀ e ∈ A, x e.1 ≠ x (tip e) := by
  obtain ⟨A,hw⟩ := wall_exists hx
  obtain ⟨k,hk,B,hB,hs⟩ := detect_aux hx ho hw le_rfl
  exact ⟨k,hk,B,hB,fun e h => (hw e).mpr (hs h)⟩
end
end IsingStability.Stopped.Susc.Free.Pei
