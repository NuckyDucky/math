# Arithmetic and geometric scales in the Alpöge–Claude argument

[Read the paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex)

These notes explore the geometry needed to control a prime sum in the Alpöge–Claude argument. They describe a construction with a shorter chain of theta lifts and smaller geometric parameters, together with an independent factorial interpretation of an arithmetic quantity in the proof. The paper explains the resulting tradeoff in the prime-error bound and its application to a fixed hypothetical zero.

The project grew out of conversations with OpenAI GPT 6.2 while working through the compact Lean formalization. All artifacts in this project were generated with AI, including the manuscript, Lean adaptations and documentation.

The original argument is due to Alpöge and Claude. The notes build on the compact Lean edition released by Luke Sernau and colleagues at Anthropic, whose README credits Claude with writing its Lean text and documentation. Rubinstein’s outline gives an accessible account of the shortened argument. [Alpöge’s announcement](https://alpo.ge/remark.pdf) · [Compact formalization at the pinned revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) · [Rubinstein’s outline](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)

## Build the paper

Install Make, `latexmk`, `pdflatex`, the AMS packages, `lmodern`, `microtype`, `geometry`, `hyperref` and `xurl`. From the repository root, run:

```sh
make paper
```

The output is `build/main.pdf`.

## Build and check the Lean development

Install Make, Git and [elan](https://github.com/leanprover/elan). The `lean-toolchain` file selects Lean 4.35.0, and `lake-manifest.json` pins Mathlib and its dependencies. From the repository root, run:

```sh
lake exe cache get
make lean
```

The default `TwoScale` library builds the reduced-scale terminal theorem and its dependencies. Dependency downloads require network access, and the build requires substantial disk space and memory. Upstream estimates 24 GB of memory and one to two hours for its build, depending on hardware and cache availability. An uncached build may take longer.

To build and run the selected axiom and dependency checks, use:

```sh
make check
```

The final line should be `Two-scale component checks passed.` The script checks 20 selected declarations for axioms outside `propext`, `Classical.choice` and `Quot.sound`, and checks their available dependencies for a named set of upstream terminal theorems.

The entry point is `src/TwoScale.lean`. The compact sources and their adaptations are included in `src/`, and the changes to upstream files are recorded in `patches/two-scale.patch`. The new comparison and exit modules are `src/VonMangoldt.lean`, `src/Scalar.lean`, `src/Exit.lean`, `src/FixedZero.lean` and `src/TwoScale.lean`.

## Verification

The Lean development was locally checked on 2 December 2026 using Lean 4.35.0 and Lake 5.0.0, with local build and dependency caches. The build and verification script passed, and 13 source files were also checked directly. The commands and results are recorded in the [local verification record](verification/PUBLICATION_AUDIT.md). The Lean sources, toolchain, configuration and lockfile match the checked files.

The dependency check covers the declarations named in its script. The factorial encoding is proved in the paper. Appendix B of the paper identifies the Lean declarations and describes the scope of the verification.

## Attribution and licenses

The upstream compact development is distributed under Apache License 2.0. Copies of its license, notice and attribution record are in `third_party/grh-compact/`. Its source in `src/Lib`, `src/New`, `src/Main.lean` and `src/Statements.lean` derives from that development, including the changes in `patches/two-scale.patch`. The notices also identify the licenses and attributions of its dependencies and adapted material.

The new contributions to this repository, including the manuscript and new Lean modules, are provided under the MIT License in `LICENSE`. Upstream-derived material, including any adapted portions of the new modules, remains subject to its original Apache License 2.0 terms and notices in `third_party/grh-compact/`.
