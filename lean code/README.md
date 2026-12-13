# Lean formalization of Theorem 1.1

*A counterexample to 3D Majda conjecture*

This directory contains the proof of Theorem 1.1 on finite-time vorticity blowup for the three-dimensional isentropic Chaplygin gas.

[Statement.lean](ChaplyginBlowup/Statement.lean#L74) defines `ChaplyginBlowup.Theorem11`.
[ActualQuantitativeOnPositiveHistory.lean](ChaplyginBlowup/ActualQuantitativeOnPositiveHistory.lean#L79) proves it.

```lean
ChaplyginBlowup.theorem11_on_actual_positive_history : ChaplyginBlowup.Theorem11
```

## Build the proof

Install Git and the Lean toolchain manager `elan`. Run all commands from the directory containing this README and [lakefile.toml](lakefile.toml).

The [toolchain file](lean-toolchain) selects Lean 4.33.0-rc2. The [Lake manifest](lake-manifest.json) fixes the versions of Mathlib and its dependencies. The first build requires internet access to fetch any missing dependencies.

```sh
lake exe cache get
lake build
```

The first command downloads the Mathlib cache. The second builds the project from source. The entry point [ChaplyginBlowup.lean](ChaplyginBlowup.lean) checks that the proof has type `ChaplyginBlowup.Theorem11` and prints the axioms it uses.

## Replay the proof in an empty Lean kernel

After the build succeeds, run

```sh
lake env lean -j1 --trust=0 --run Review/Theorem11FromEmptyKernel.lean ChaplyginBlowup ChaplyginBlowup.theorem11_on_actual_positive_history
```

The [replay script](Review/Theorem11FromEmptyKernel.lean) collects the declarations used by the proof, including their dependencies in Mathlib. It starts with an empty kernel environment, rechecks these declarations, and verifies that the resulting theorem has type `ChaplyginBlowup.Theorem11`.

The script permits only the axioms `propext`, `Classical.choice`, and `Quot.sound`. A successful run exits with status 0 and ends with the following line.

```text
Replayed into the empty kernel: ChaplyginBlowup.theorem11_on_actual_positive_history
```

## License

We license our Lean source code in this directory and its subdirectories under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). This license does not cover the paper, its LaTeX source, or its figures.

## Third-party code

The [ThirdParty](ThirdParty/) directory contains the licenses and attribution notices for the third-party code used in this project.
