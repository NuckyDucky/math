# Local Lean verification, 2 December 2026

The included Lean sources and build configuration were checked on arm64 macOS (Darwin 24.6.0). The project used its pinned toolchain, Lean 4.35.0 and Lake 5.0.0 at Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with the dependency revisions in the included project lockfile. The run reused local Lake build and dependency caches.

From the root of the Lean project, `bash verification/two_scale/check.sh` exited 0. Lake reported `Build completed successfully (9845 jobs).` The expanded traversal visited 207,832 declarations across the diagonal and reduced-scale nonvanishing and zeta conclusions and the separate sharp prime-error estimate. It found none of the listed upstream terminal declarations. All 20 axiom reports contained only `propext`, `Classical.choice`, and `Quot.sound`. The script finished with `Two-scale component checks passed.`

The audit printed the statements of `reduced_scale_nonvanishing`, `reduced_scale_zeta_zeros_on_line`, and `eventually_primeError_sharp`. The last gives the eventual upper bound `(23 + η) * φ(N₀) * x^(5ε - q/2) + x^(-10^6)` for fixed `η > 0`, `1/2 ≤ q ≤ 1`, and `0 < ε/q < 1/100`.

Direct source rechecks used the project options:

```sh
lake env lean --tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -DmaxHeartbeats=4000000 FILE
```

Each of the 13 files exited 0. The files under `src/New/` were `Data/AdmissibleData.lean`, `Data/Magnitudes.lean`, `Seesaw/IndexTypes.lean`, `Trace/GoodIdempotent.lean`, `Exchange/RowsReached.lean`, `Columns/MarkedPrimeType.lean`, `Columns/SizeEstimates.lean`, `Data/DataExist.lean`, `Data/TwoScaleExist.lean`, and `Endgame/LongForms.lean`. The other files were `src/Scalar.lean`, `src/Exit.lean`, and `src/FixedZero.lean`.

The supported target is `TwoScale`. The dependency traversal checks for the specific declarations named in the script. The factorial observations in Appendix A are proved in the manuscript.
