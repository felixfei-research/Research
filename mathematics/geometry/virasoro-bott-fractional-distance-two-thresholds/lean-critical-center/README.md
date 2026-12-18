# Critical central separation on the Virasoro–Bott circle extension

This verifies the nonzero-center separation argument in the paper's section “A critical estimate for the center.” For a piecewise smooth path represented by the classical periodic lift and profile charts in the source, with the stated continuity, Fourier summability, and integrability conditions, it proves
`|A(T)| ≤ L + π L² exp(π L)`,
where `L` is the integral of the actual inhomogeneous critical Fourier speed and right central velocity in Euclidean combination. The central velocity is the derivative of the original Bott right-translation coordinate with the inverse lift frozen at the evaluation time. For each prescribed nonzero central displacement there is a positive lower bound on the lengths of all paths in this class from zero center and zero initial log-Jacobian. This permits a finite set of joints and requires no derivative at a joint. It does not assert the base distance theorem, or supply a separate equivalence of smooth-mapping-space definitions with the explicit chart class.

The proof includes the full signed Fourier commutator of the physical Eulerian product, its actual differentiated energy, and the periodic change of variables in the Bott cocycle. The endpoint and proof audit are in `WholePath.lean` and `VerifyCriticalCenter.lean`.

## Replay with a prepared pinned cache

Use Lean 4.24.0 and point `LEAN_PACKAGES` to a prepared Lake packages directory with the exact tracked revisions in `lake-manifest.json` and the dependencies already built. Optionally set `LEAN_BIN` to the pinned Lean executable instead of using `lean` on PATH.

```bash
LEAN_PACKAGES=/path/to/.lake/packages bash verify.sh
```

The verifier checks the locked dependencies and source hashes before and after replay, builds every local module in an isolated temporary output directory, and checks the exact named endpoint axiom reports. It avoids downloading dependencies or building the cache.
