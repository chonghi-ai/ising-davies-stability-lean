import ClockConcatPair

/-! # Joining and restricting two-time laws preserves window witnesses -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


variable {A B : Type} [Fintype A] [DecidableEq A] {s : Finset ℝ}
    {p : A → Spin A → ℝ} {depth : A → ℕ} {k : ℕ} {x : A} {t u y : ℝ}
    {Q : ClockJoint A s} {P : ClockPairMass A s}

theorem pushMass_lower {X Y : Type} (f : X → Y) {v : X → ℝ}
    (h : Summable v) (hn : 0 ≤ v) (z : X) : v z ≤ pushMass f v (f z) :=
  le_hasSum (h.subtype (fun a => f a = f z)).hasSum ⟨z,rfl⟩ (fun a _ => hn a.val)

theorem ClockPairLaw.first (h : ClockPairLaw s p depth k u Q P)
    (hw : HasSum (clockRecordWeight (A := A) s u) 1) :
    pushMass Prod.fst P = clockJointMass s Q := by
  change pushMass (Prod.fst ∘ clockFuture s) P = _
  rw [← pushMass_trans _ _ _ h.2.1.summable,h.2.2.1]
  exact pushMass_first _ hw

theorem ClockPairLaw.merged (h : ClockPairLaw s p depth k u Q P)
    (hQ : WindowWitness s p depth k x t y Q)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s)
    (hp : ∀ i σ, p i σ ∈ s) (hu : 0 ≤ u) :
    ∃ y', WindowWitness s p depth k x (t+u) y' (clockMergedLaw s P) := by
  have : Nonempty A := ⟨x⟩
  have hg := clockRecordWeight_one s A hs h1 hu
  have hm := clockJointMass_summable s Q hs h1 hQ.1 hQ.2.1
  have hz := pushMass_one (clockMerged s) h.2.1
  have hn : ∀ n a m U, 0 ≤ clockMergedLaw s P n a m U :=
    fun _ _ _ _ => tsum_nonneg (fun z => h.1 z.val)
  have hMarg : ClockMarginals s (t+u) (clockMergedLaw s P) := by
    apply (clockRecord_marginal s (clockMergedLaw s P) _ hz.summable).mpr
    let f : ClockAtom A s × ClockRecord A s → ClockRecord A s × ClockRecord A s :=
      Prod.map Sigma.fst id
    have hp' : pushMass f (pushMass (clockFuture s) P) =
        fun z => clockRecordWeight s t z.1 * clockRecordWeight s u z.2 := by
      rw [h.2.2.1, show f = Prod.map Sigma.fst id from rfl,
        pushMass_prod _ _ hm hg.summable (fun _ => hQ.1 _ _ _ _)
          (fun _ => clockRecordWeight_nonneg s hs hu _),
        pushMass_id,(clockRecord_marginal s Q t hm).mp hQ.2.1]
    rw [pushMass_trans _ _ _ h.2.1.summable] at hp'
    change pushMass Sigma.fst (pushMass (clockMerged s) P) = _
    rw [pushMass_trans _ _ _ h.2.1.summable]
    change pushMass ((fun z : ClockRecord A s × ClockRecord A s => clockConcat s z.1 z.2) ∘
      (f ∘ clockFuture s)) P = _
    rw [← pushMass_trans _ _ _ h.2.1.summable,hp']
    exact clockConcat_push s t u
  have hloc (a : ClockAtom A s) (ha : 0 < clockJointMass s (clockMergedLaw s P) a) :
      localHistory s p depth k (clockEncode s a.1.2) a.2 := by
    obtain ⟨z,rfl,hz'⟩ := pushMass_pos (clockMerged s) P a ha
    have hzt : 0 < clockJointMass s Q z.1 := by
      rw [← h.first hg]
      exact hz'.trans_le (pushMass_lower Prod.fst h.2.1.summable h.1 z)
    obtain ⟨v,hv,hz''⟩ := hQ.2.2.1 _ _ _ _ hzt
    exact clockContinue_join s p depth k z.1.1 z.2.1 z.1.2 z.2.2
      ((rawHistory_iff_local s p depth k hp _ _ _ hv _).mp hz'') (h.2.2.2 z hz')
  have hsum : Summable (fun n => ∑ a, ∑ m, terminalMoment x (clockMergedLaw s P n a m)) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
      fun _ _ => (terminalMoment_bounds x _ (hn _ _ _)).1)
      (fun _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        (terminalMoment_bounds x _ (hn _ _ _)).2)
      (clockJoint_normalized s _ _ hMarg hs h1).summable
  refine ⟨_,hn,hMarg,?_,hsum.hasSum⟩
  intro n a m U hU
  have hv := clockJoint_cell s _ hs hn hMarg hU
  exact ⟨_,hv,(rawHistory_iff_local s p depth k hp a _ m hv U).mpr (hloc ⟨⟨n,a,m⟩,U⟩ hU)⟩

theorem ClockPairLaw.clip [Fintype B] [DecidableEq B]
    (h : ClockPairLaw s p depth k u Q P) (hQ : WindowWitness s p depth k x t y Q)
    (hs : ∀ v ∈ s, v ∈ Set.Icc (0:ℝ) 1) (h1 : 1 ∈ s) (hu : 0 ≤ u)
    (e : B ↪ A) (q : B → Spin B → ℝ) (dB : B → ℕ) (l : ℕ)
    (hd : ∀ b, dB b < l → depth (e b) < k)
    (hp : ∀ b, dB b < l → ∀ σ, q b (σ ∘ e) = p (e b) σ) :
    ClockPairLaw s q dB l u (projectJoint s e Q) (clockPairClip s e P) := by
  have : Nonempty A := ⟨x⟩
  have hg := clockRecordWeight_one s A hs h1 hu
  have hm := clockJointMass_summable s Q hs h1 hQ.1 hQ.2.1
  refine ⟨fun _ => tsum_nonneg (fun z => h.1 z.val),pushMass_one _ h.2.1,?_,?_⟩
  · rw [clockPairClip,pushMass_trans _ _ _ h.2.1.summable]
    change pushMass (Prod.map (clipAtom s e) (clockClip s e) ∘ clockFuture s) P = _
    rw [← pushMass_trans _ _ _ h.2.1.summable,h.2.2.1,
      pushMass_prod _ _ hm hg.summable (fun _ => hQ.1 _ _ _ _)
        (fun _ => clockRecordWeight_nonneg s hs hu _),clockRecordWeight_clip s e hs h1 hu]
    rfl
  intro z hz
  obtain ⟨a,rfl,ha⟩ := pushMass_pos (clipClockPair s e) P z hz
  exact clockContinue_clip s q dB l e p depth k hd hp _ _ _ (h.2.2.2 a ha)

end
end IsingStability.Stopped
