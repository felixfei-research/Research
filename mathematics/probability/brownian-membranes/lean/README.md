# Finite stopped budget for Brownian membranes

This module verifies the bounded-horizon, finite-outcome version of the telescoping argument in §5, equation (14), flat-membrane.md at public revision 7505bfc1bd18e8f5e8196284354d71871cc7ae45 (blob 12447f3f09ffb40dfe4b059d098b917f3e37735f). It proves the deterministic stopped duration bound and then the exact mean budget Kρ/c from normalized nonnegative weights, a common clipped payoff, and supplied mean gain inequalities. It does not prove the mean gain, Brownian stopping or local time statements, or equation (12).

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits both named theorems.
