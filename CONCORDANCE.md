# Theorem guide

*Uniform stability of rapid mixing for the dissipative part of a ferromagnetic Ising Davies generator*

The guide follows the numbering of manuscript version 7. It covers 34 numbered statements, including Remark 6.6, and the application in Appendix A. Links point to Lean source lines. Names in the tables are relative to `IsingStability.Stopped` unless a narrower namespace is specified.

An entry identifies the formal result to inspect first. Some claims use several declarations, and some follow by specialising a stronger result. The notes identify these cases and alternative arguments. Lean checks the formal statements with their hypotheses. Matching them to the paper and assessing the cited literature are separate tasks.

## Model and assumptions

Both main theorems concern the dissipative part of the Davies generator with equal transverse weights, positive coupling, finite nonnegative inverse temperature and nonnegative dephasing. The dimension is positive and torus side lengths are at least three. Quantum distances use the full trace norm. Perturbations are additive local generators.

For Theorem 1.1, [`FullTorusCharacterization`](lean/FullTorus.lean#L15) lists the equivalences. [`IsingRegion`](lean/PhaseRelaxation.lean#L15) handles dimension one separately because the critical inverse temperature is infinite there. The definition of [`Susc.Free.SL.criticalBeta`](lean/Plus27Inf.lean#L11) uses positive spontaneous magnetisation.

For Theorem 1.2, [the family definitions](lean/Uniform48.lean#L26) give the order of the quantifiers and retain the extended critical value. Some intermediate results in this development take estimates as explicit arguments. The two main theorems below use the physical critical value. Neither has an external Ising theorem as an additional premise.

## Main theorems

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Theorem 1.1 · Full-torus characterisation | [`Paper.main`](lean/Bridge33.lean#L26) | The four conditions are also equivalent to stability for every positive weighted budget. The proof uses [`Good.real_torus`](lean/Good31Torus.lean#L36) and [`Paper.relax_iff`](lean/Bridge33.lean#L13). |
| Theorem 1.2 · Uniform stability over parameter families | [`Family48.allFamilies55`](lean/Uniform55.lean#L26), [`Family48.characterization55`](lean/Uniform55.lean#L14) | The first entry is for all nonempty families. The second also covers the empty family. The common constants precede the choices of model and volume. |

## Local dynamics and distance

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Lemma 2.1 · Local identities | [`local_identities`](lean/Lemma21.lean#L30) | The four parts are grouped in `LocalIdentities`, including the action on diagonals. |
| Lemma 2.2 · Mixing at successive times | [`mixing_at_successive_times`](lean/Lemma22.lean#L57) | The central estimate uses an absorbing projection. [`mixing_of_limit`](lean/Lemma22.lean#L69) and [`mixing_of_invariant`](lean/Lemma22.lean#L74) supply the two cases. |

## Oscillation and reduction

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Lemma 3.1 · Pauli averaging | [`pauli_averaging`](lean/Lemma31.lean#L73) | Includes the subset estimate, scalar average and reverse bound. |
| Lemma 3.2 · Local maps | [`local_map_bound`](lean/Lemma32.lean#L32) | The map annihilates the identity. Its norm is taken after extension to the full algebra. |
| Lemma 3.3 · Propagation bound | [`common_propagation_bound`](lean/Lemma33.lean#L75) | Uses the common comparison matrix and its rate bound. |
| Lemma 3.4 · Dephasing | [`dephasing_bounds`](lean/Lemma34.lean#L58) | Gives the commutation and decay estimates for the reduced and perturbed evolutions. |
| Proposition 3.5 · Switching off the perturbation near one site | [`switch_off_near_site`](lean/Proposition35.lean#L57) | Bounds the sum of the errors from deleting terms near each centre. |
| Lemma 3.6 · Discarding coherences in the ball | [`discard_ball_coherences`](lean/Lemma36.lean#L31) | Includes commutation with the pinching map on the ball. |
| Proposition 3.7 · Fixed-volume stability | [`fixed_volume_stability`](lean/Proposition37.lean#L79) | The perturbation threshold here can depend on the torus size. |

## Stopped coupling

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Lemma 4.1 · Stopped comparison | [`stopped_comparison`](lean/StoppedComparison.lean#L44) | The comparison torus and the target torus may have different sizes. The finite-torus disagreement remains on the right-hand side. |
| Lemma 4.2 · Reduction to a common exterior state | [`reduce_to_common_exterior`](lean/Lemma42.lean#L37) | The supremum in the formal statement gives equality. |
| Lemma 4.3 · Interior updates and common evolution | [`interior_updates_and_common_evolution`](lean/Lemma43.lean#L99) | Combines the interior update formula, common evolution and block invariance. |
| Lemma 4.4 · Marginal identities | [`coupled_marginal_identities`](lean/Lemma44.lean#L120) | Use [`physical_marginals`](lean/PhysicalSplit.lean#L115) and [`torus_marginals`](lean/TorusInstance.lean#L77) to apply the abstract identity. [`killed_trace_loss`](lean/Lemma44.lean#L153) gives the trace loss. |
| Lemma 4.5 · Stopped decomposition | [`stopped_decomposition`](lean/Lemma45.lean#L97) | Separates the surviving term and the integral over first exits. |
| Lemma 4.6 · Finite approximation and mass balance | [`finite_approximation_and_mass_balance`](lean/Lemma46.lean#L51) | The abstract statement takes an embedding and threshold hypotheses. See [`torus_finite_approximation_and_mass_balance`](lean/Lemma46.lean#L82) and [`exit_mass_balance`](lean/ExitMass.lean#L68) for the application and mass identity. |
| Lemma 4.7 · Pathwise comparison | [`pathwise_comparison`](lean/Lemma47.lean#L40) | The comparison controls disagreements at each prefix of the update sequence. |
| Lemma 4.8 · Finite speed | [`finite_speed_ordered_paths`](lean/Lemma48.lean#L35) | The forward and backward estimates count ordered paths. |

## Stability on full tori

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Theorem 5.1 · Finite-size criterion | [`finite_size_criterion`](lean/Theorem51.lean#L39) | The comparison test is a hypothesis. [`finite_size_criterion_nat`](lean/Theorem51.lean#L69) gives the integer-time formulation. |
| Theorem 5.2 · Finite-volume stability | [`stability_of_polylog_mixing`](lean/Theorem52.lean#L53) | Assumes polylogarithmic mixing of the unperturbed full tori. The conclusion covers all positive weighted budgets. |
| Corollary 5.3 · Restrictions as a sufficient hypothesis | [`stability_of_uniform_restrictions`](lean/Corollary53.lean#L62) | Assumes `UniformRestrictionMixing`. [`full_profile_of_restrictions`](lean/Corollary53.lean#L32) uses radii large enough to cover the entire torus. The identification with the cited definition is a mathematical comparison. |

## Parameter region and bath weights

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Lemma 6.1 · Fixed-time comparison | [`ClockGrid.Schedule.Origin.lemma61`](lean/Block32Main.lean#L1220) | Identifies the shared-clock profile with the finite-volume limit and bounds the fixed-time error. |
| Corollary 6.2 · Stability from classical relaxation | [`ClockGrid.Schedule.Origin.cor62`](lean/Block32Main.lean#L1244) | The Lean statement gives equivalences for both weighted budgets and fixed range. |
| Proposition 6.3 · Classical relaxation | [`Paper.classical`](lean/Bridge33.lean#L32) | The formal proof obtains the positive-field box estimate via [`Good.point_cdr`](lean/Good31CDR.lean#L26). It uses [`Wing.sub_gap`](lean/Wing30Decay.lean#L72) below the critical point. |
| Proposition 6.4 · Zero field at and below the critical temperature | [`Susc.Rate.uniform_time`](lean/Rate28MSW.lean#L51) | [`Susc.Rate.phase_iff`](lean/Rate28MSW.lean#L37) translates the critical condition. The formal proof uses [`Susc.Rate.uniform_gap`](lean/Rate28MSW.lean#L42) and covers all side lengths at least three. It does not require the written argument for colouring an odd torus. |
| Corollary 6.5 · Unequal transverse weights | [`Paper.weighted`](lean/Bridge33.lean#L36) | Assumes the modified damping rate is strictly positive. The formal result includes the finite-size test and the stability implication. |
| Remark 6.6 · A single transverse coupling | [`Weighted.endpoint_two_states`](lean/PureTransverse.lean#L852) | At unit transverse weight, zero field and zero dephasing, [`Weighted.endpoint_conserved`](lean/PureTransverse.lean#L844) proves conservation. [`Paper.opposite`](lean/Bridge33.lean#L84) gives distinct stationary cluster points of time averages. |

## Restricted generators

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Proposition 7.1 · With additional dephasing | [`proposition_71`](lean/RegionResults.lean#L26) | Requires positive additional dephasing. [`regionXi_spin_formula`](lean/RegionFormula.lean#L18) expands the channel. [`proposition_71_v2`](lean/RegionResults.lean#L32) gives the displayed bound with factor two. |
| Proposition 7.2 · Restricted generators without dephasing | [`proposition_72`](lean/RegionResults.lean#L41) | At zero additional dephasing the entry covers (a) and (b). Use [`regionXi_field_formula`](lean/RegionFormula.lean#L39) for the channel and [`coherentBoundary_exact`](lean/CoherentBoundary.lean#L106) and [`coherentBoundary_ball_iff`](lean/CoherentBall.lean#L12) for (c). |
| Corollary 7.3 · Classical reduction | [`corollary_73`](lean/Corollary73.lean#L14) | Relates the quantum and frozen classical mixing criteria for families of regions. |

The example following Proposition 7.2 uses [`Fixed34.fixed_iff_flow`](lean/Fixed34.lean#L67) and [`Fixed34.dim_squares`](lean/Fixed34.lean#L92). For the planar ball of radius one, [`Fixed34.plane`](lean/Fixed34.lean#L107) gives dimension 70 for the fixed algebra and 16 for its diagonal comparison.

## Estimates on regions

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Lemma 8.1 · Single-neighbour influence | [`single_neighbour_influence`](lean/Lemma81.lean#L47) | The rate is positive under the stated influence condition. See [`influence_line_lt_one`](lean/InfluenceTorus.lean#L87) and [`influence_plane_lt_one`](lean/InfluenceTorus.lean#L92) for the special cases. |
| Corollary 8.2 · All subsets in the subcritical regime | [`Wing.corollary82`](lean/Wing30Decay.lean#L57) | Strictly subcritical, with fixed field. The formal proof derives [`Wing.frozen_LSI`](lean/Wing30LSI.lean#L22) and uses [`Wing.of_LSI`](lean/Wing30Decay.lean#L46) for the regional bound. |
| Proposition 8.3 · Thin regions | [`proposition_83`](lean/Proposition83.lean#L30) | Assumes positive spontaneous magnetisation at zero field in the lower-dimensional model and $h=2J$ in the ambient torus. The Lean parameter `d` is the dimension of the slab interior, and `2*n+1` is the paper’s odd width. |

## High-temperature comparison

| Paper | Lean entry | Scope and supporting results |
|---|---|---|
| Appendix A · Comparison with a high-temperature criterion | [`Cover.appendix`](lean/Block32Main.lean#L1038) | The main entry applies the sufficient test (A.2). See [`appendix_A1`](lean/AppendixDifference.lean#L55) for the local norm and [`Cover.mrsct`](lean/Block32Main.lean#L1033) for the finite qubit cover estimate. The general theorem in the cited literature is outside this comparison. |

## Reading the proof of Theorem 1.2

The entries in this table are relative to `IsingStability.Stopped.Family48`. Conditions (A)–(D) are the geometric criterion, classical relaxation, unperturbed polylogarithmic mixing and stability, respectively.

| Passage | Lean declarations | Role |
|---|---|---|
| Shared clocks | [`atTime_eq_limit`](lean/Uniform48.lean#L391), [`physical_iff`](lean/Uniform48.lean#L397) | Identifies the disagreement probability with the limiting profile used in (B). |
| §6.4, signed fields and compactness | [`familyTest52_abs`](lean/Criterion52.lean#L280), [`tableClosure53_compact`](lean/Finite53.lean#L51), [`tableTest53_continuous`](lean/Finite53.lean#L104) | Reduces to the absolute field and passes to the compact closure of update tables. |
| (6.7)–(6.9) | [`uniform_dephasing`](lean/Dephasing51.lean#L289), [`criterion52`](lean/Criterion52.lean#L761), [`small_family52`](lean/Criterion52.lean#L717) | Supplies the common damping bound, finite test and treatment of small tori. |
| §6.4, finite limits | [`finite_family53`](lean/Finite53.lean#L307), [`positive_gap53`](lean/Finite53.lean#L278), [`strict_zero53`](lean/Finite53.lean#L226) | Handles finite limits and the zero-interaction endpoint. |
| §6.4, limits at infinity | [`pair_drift54`](lean/Stability54.lean#L76), [`saturated_gap54`](lean/Stability54.lean#L160), [`saturated_strict54`](lean/Stability54.lean#L179) | An estimate for two adjacent spins gives a strict test. The paper uses a two-clock event. |
| (A) → (D) | [`finite_subcover54`](lean/Stability54.lean#L213), [`stable_of_region54`](lean/Stability54.lean#L300) | Uses a finite subcover to obtain a common threshold. |
| (D) → (B), (C) | [`stable_relax`](lean/Uniform48.lean#L189), [`stable_rapid`](lean/Uniform48.lean#L133) | Uses the unperturbed case of stability. |
| (B) or (C) → (A) | [`zero_necessary_actual`](lean/Necessity50.lean#L20), [`bounded_of_relax_or_rapid`](lean/Polar49.lean#L160), [`necessary_family`](lean/Necessity50.lean#L28) | Excludes critical zero-field limits and bounds the deficit using polarised starts. |
| (6.10) | [`escape_three`](lean/Polar49.lean#L165) | A separate estimate on the torus of side three. |
| One dimension | [`line_iff55`](lean/Uniform55.lean#L51), [`line_interval55`](lean/Uniform55.lean#L57) | Only boundedness of the deficit remains. The same constants work for all fields on each strip $0 \leq \beta J \leq K_0$. |
| (1.6) | [`ray_iff55`](lean/Uniform55.lean#L31), [`weak_ray55`](lean/Uniform55.lean#L37) | Covers all finite inverse temperatures, including zero. The exact condition is $\lvert h\rvert \geq 2dJ$. Below this threshold, a nonzero field gives pointwise stability only. |

## Detailed index

[CONCORDANCE.tsv](CONCORDANCE.tsv) expands the manuscript’s 120 source rows into 260 links to 210 distinct Lean declarations. Repeated entries preserve different uses of a declaration. Additional references in this guide help locate definitions and special cases.

- The `v7_TeX_lines` column gives inclusive, one-based line numbers in the version 7 TeX source. These are historical locators. Use result numbers to navigate other layouts.
- The `source` and `line` columns refer to this source tree. The full declaration name is suitable for a Lean query after importing the corresponding module.
- A proof or clause entry records a mathematical connection. It need not be an individual proof of the entire passage or a direct dependency of the final theorem. Proposition 6.4, §6.4 and numbered equations are distinguished by their labels.
