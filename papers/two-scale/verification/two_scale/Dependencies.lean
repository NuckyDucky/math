import FixedZero
import Lean.Util.FoldConsts

open Lean Elab Command

/- Traverse declaration types and available bodies, rejecting the reference
    development's terminal theorems. This does not replace a mathematical
    review of all intermediate dependencies. -/
run_cmd do
  let env ← getEnv
  let banned : Array Name := #[`New.grh, `New.zeta_zeros_on_line,
    `riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
    `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive]
  let mut seen : Std.HashSet Name := {}
  -- The sharp quantitative theorem is separate from the terminal RH path.
  let mut pending : Array Name := #[`two_scale_zeta_zeros_on_line, `reduced_scale_zeta_zeros_on_line,
    `two_scale_nonvanishing, `reduced_scale_nonvanishing, `eventually_primeError_sharp]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if !seen.contains name then
      seen := seen.insert name
      if banned.contains name then
        throwError "Forbidden terminal dependency: {name}"
      let some info := env.find? name | throwError "Missing dependency: {name}"
      pending := pending ++ info.type.getUsedConstants
      if let some value := info.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
  logInfo m!"Dependency traversal passed: {seen.size} declarations; no listed terminal theorem."
