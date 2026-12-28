# Lean 4 proofs for Ising Davies stability

**Author** — Tsung-Hsi Tsai

**RC2** · [MIT License](LICENSE) · [Third-party notices](NOTICE.md) · Copyright (c) 2026 Academia Sinica

This project accompanies *Uniform stability of rapid mixing for the dissipative part of a ferromagnetic Ising Davies generator*. The [theorem guide](CONCORDANCE.md) covers the 34 numbered statements and the appendix. For all 260 links between the manuscript and the formal development, see the [detailed index](CONCORDANCE.tsv).

| Result | Starting point | What to inspect |
|---|---|---|
| Theorem 1.1 | [Paper.main](lean/Bridge33.lean#L26) | Fixed model at the physical critical inverse temperature |
| Theorem 1.2 | [Family48.allFamilies55](lean/Uniform55.lean#L26) | Uniform constants for every nonempty family |
| Empty family included | [Family48.characterization55](lean/Uniform55.lean#L14) | The equivalences for a given family |
| Field threshold | [Family48.ray_iff55](lean/Uniform55.lean#L31) | All finite inverse temperatures, including zero |
| Worked examples | [Examples55.lean](checks/Examples55.lean) | Nineteen uses of the family theorem and its consequences |

The names are relative to `IsingStability.Stopped`. The two main results refer to the dissipative dynamics. The formalisation uses some alternative proofs. The guide identifies their relationship to the written arguments. A kernel check concerns the formal statements, including their assumptions. Interpreting those statements and checking the literature require separate review.

## Check the distribution offline

From the extracted root, run the following commands with Python 3.11 or later. They use only the standard library.

```sh
python3 verify.py
python3 verify.py --trace Paper.main Good.point_cdr
python3 verify.py --trace Family48.allFamilies55 Family48.characterization55
```

The first command checks the distribution digests, the local import order, the upstream pins, the source theorem locations, the concordance and the archived axiom and replay records. The other commands also display a shortest path through the recorded project references. An edge can occur in a type, a body or a structural declaration. A reference alone does not identify an external premise.

**Verification status.** The archived checks cover the 1,012 project modules in Batch 34 and the eight incremental family modules in Batches 48 through 55. All 1,020 proof sources and 41 client files are unchanged. The evidence was checked offline during preparation. A new Lean run on this combined distribution has not been performed.

## Rebuild and replay

Use Bash, Python 3.11 or later, a UTF-8 locale, Lean 4.37.1 including `leanchecker`, and a populated mathlib4 checkout. The recorded platform was Linux x86-64. The external libraries and toolchain are trusted inputs. This distribution contains no compiled objects.

| Dependency | Frozen revision |
|---|---|
| Lean | `6be762c4573d467cf3159beda61a8e74cc269a36` |
| mathlib4 | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| mathlib dependencies | [Eight packages and the mathlib revision](upstream/upstream.tsv) |

For an existing checkout, substitute its absolute path. The optional second argument names a new output directory outside the source tree. Use an unused name on each run.

```sh
bash replay.sh /absolute/path/to/mathlib4 ../ising-stability-replay
```

To prepare a checkout from scratch, start in the project root with Git, elan and network access. Use unused sibling directories. The other Ising proof distribution can share the same populated checkout.

```sh
(
  set -eu
  project="$PWD"
  git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4-ising
  cd ../mathlib4-ising
  git checkout --detach 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
  elan toolchain install leanprover/lean4:v4.37.1
  lake exe cache get
  mathlib="$PWD"
  cd "$project"
  bash replay.sh "$mathlib" ../ising-stability-replay
)
```

The two projects use flat imports. The [Lake manifest](upstream/mathlib-manifest.json) describes the upstream checkout. If the external cache is incomplete, build the required libraries in that checkout before replay. The runner verifies the manifest and 10,187 upstream source hashes. It then compiles the project in a fresh temporary directory in dependency order, treating warnings as errors. Each project module is replayed with `leanchecker --verbose`. Set `ISING_REPLAY_JOBS=1` to run sequentially. The default allows two independent modules at a time.

Next, the runner checks the 41 client files, scans all project constants for unexpected axioms and checks the printed axiom lists for source theorems. It compares the resulting inventory and theorem table with the archived data. Two readers extract references from the imported environment and from individual compiled modules. Both graphs must match the recorded project graph. A failed check exits with nonzero status.

## Read the evidence

- [Module order](evidence/modules.txt) and [source digests](evidence/sources.tsv) identify the 1,020 inputs. The family theorem needs no intermediate experimental modules. Counts of prerequisite objects in the [historical logs](evidence/logs) describe the incremental build cache used at the time.
- [Theorem index](evidence/theorems.tsv) lists 5,605 explicit theorems and lemmas with source locations. [Declaration inventory](evidence/inventory.json) lists 11,538 constants including generated declarations. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. See [the audit program](tools/audit.py).
- [Project references](evidence/references.json) records each declaration name followed by three arrays of zero-based row indices for type, body and structural references. This graph combines the Batch 34 graph with the eight increments. The historical log files retain their original scope. No private archive is needed for either command.
- [SHA256SUMS](SHA256SUMS) detects changes relative to this copy. It is unsigned. The version 7 TeX file used for the concordance has SHA-256 `89f87d8b81af8e705b0df41c4ee5f7fc3141b220ab7fc59fab9af304bb7220f2`. Paper revisions and software releases are numbered independently.
- Under the author’s direction, ChatGPT and Claude carried out the mathematical derivations, wrote the manuscript and formalized the proofs in Lean. The paper describes AI involvement and the limits of human review. See [distribution notes](NOTICE.md) for the scope of this package.
