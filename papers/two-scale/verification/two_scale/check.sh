#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
report="$(mktemp "${TMPDIR:-/tmp}/two-scale-axioms.XXXXXXXX")"
trap 'rm -f "$report"' EXIT
cd "$root"
lake build
lake env lean "$here/Dependencies.lean"
lake env lean "$here/Audit.lean" | tee "$report"
python3 - "$report" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text()
names = ["reduced_scale_nonvanishing", "reduced_scale_zeta_zeros_on_line",
         "Data.sharp_ratios", "Data.sharp_coefficient_tendsto",
         "Data.eventually_collective_twenty_three", "eventually_collective_twenty_three",
         "eventually_primeError_twenty_three", "Data.sharp_scale_bound",
         "eventually_primeError_sharp", "Data.integral_forms_long_sharp", "Data.collective_unrounded_sharp",
         "Data.collective_normalized_sharp", "sharp_constant_limit",
         "Data.primeSum_le_twenty_logB", "Data.collective_unrounded", "fixed_zero_exponents",
         "eventually_primeError_from_collective", "fixed_zero_from_collective",
         "two_scale_nonvanishing", "two_scale_zeta_zeros_on_line"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", text)
    if not match:
        raise SystemExit(f"Missing axiom report: {name}")
    axioms = {s.strip() for s in match.group(1).split(",") if s.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(axioms - allowed)}")
PY
echo "Two-scale component checks passed."
