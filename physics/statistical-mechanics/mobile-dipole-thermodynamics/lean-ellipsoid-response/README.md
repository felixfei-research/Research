# Variational ellipsoid response and internal-field sign

This supplements Eqs. (3)–(4) and the ellipsoid response argument of the [mobile-dipole manuscript](../proof.md). The actual infimum of the reduced applied-field functional is attained at a unique moment. That moment also attains the intrinsic infimum at E−4πNm; the two attained values differ by **minus** 2π⟨Nm,m⟩. The effective domain need not be closed; the theorem uses the closed epigraph, bounded effective domain, a finite lower bound, and convexity. The finite-dimensional positive definite tensor gives coercivity by compactness, and the negative minimizing moment is the Fréchet derivative for every applied field, with globally Lipschitz response.

The abstract macroscopic profile theorem additionally shows that a constant profile attains the ellipsoid minimum (and any other minimizing profile has the same average). It proves the orthogonal splitting from the declared ellipsoid cross identity and uses the declared local Jensen inequality and constant-profile feasibility. These represent the manuscript's Eq. (21) and its macroscopic profile setting. The Lean supplement does not derive the Newton potential/physical projection identity, the microscopic thermodynamic limit, a concentration result or a needle limit. The previously published finite ellipsoid trace computation is separate.

## Replay

Use Lean 4.24.0 and an already built, trusted dependency cache matching all nine revisions in the lock file:

    LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh

The runner compiles the included sources in disposable output, verifies both pre- and post-build checksums, and checks the five named audits. It neither downloads dependencies nor changes the supplied cache.
