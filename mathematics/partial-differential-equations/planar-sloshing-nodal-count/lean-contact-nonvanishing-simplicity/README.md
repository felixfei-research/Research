# Contact nonvanishing and the real sloshing eigenspace

This Lean development verifies the contact obstruction and simplicity argument in Part I, §§2–4 of [Simplicity and exact free-surface nodal counts for planar sloshing](https://github.com/felixfei-research/Research/blob/c052a23a09e46134a1377b833b9eb20a229178fd/mathematics/partial-differential-equations/planar-sloshing-nodal-count/proof.md), source blob `36714d64ec919eb4587eb8385c01257a7a637f90`.

For a nonzero real positive eigenspace with the printed weak half-plane and reflected chart inputs, the same eigenspace has dimension one, and every nonzero mode has nonzero trace at both contacts. `SloshingContact.actual_planar_sloshing_contact_nonvanishing_and_simple` includes both statements. The formal proof differentiates the Poisson height integral, derives strict positivity and continuity of the derivative from the nonzero water-side height, and obtains the singular weight estimate by rescaling an integrable power kernel. Weighted integrability starts the Hilbert–Sobolev bootstrap; finitely many strict exponent steps yield square-integrable flux and the contact boundary term tends to zero. The interior derivative identity gives the finite-interval integration by parts. A left tail sequence derived from the weighted mass and the Hilbert skew identity make the exhaustion contribution vanish. Testing the original weak energy relation at the mode then rules out a nonzero mode in either contact kernel.

Inputs retain the conformal/weak prerequisites explicitly: the normalized Riemann and reflected charts, their boundary height and finite arclength mass, the corner Hölder estimate, the actual weak trace linkage to the Hilbert transform (with no affine term), Hilbert boundedness/one-dimensional Sobolev and real skew-pairing, and the classical interior trace regularity and connected zero-energy/zero-trace principle. The code does not construct the Riemann charts, the Hilbert transform, the physical Sobolev eigenproblem or its compact spectrum, or formalize the passage to complex eigenspaces. It does not prove the Part II nodal-count theorem.

Use Lean 4.24.0 and the exact prepared package checkout revisions in `lake-manifest.json`.

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The verifier checks compiler, dependency and source pins, then compiles in fresh scratch space and audits the named results without downloading or altering the cache.
