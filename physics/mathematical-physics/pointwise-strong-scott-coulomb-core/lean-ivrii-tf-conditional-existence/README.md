# Physical Strong Scott comparison with Thomas–Fermi existence via the direct method

This source-only supplement extends [the derived Thomas–Fermi variational Euler equation](../lean-ivrii-tf-variational-comparison/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). The manuscript and prior packages are unchanged.

The earlier direct-method supplement isolated the exact remaining generic premise: weak sequential compactness of a bounded sequence of real L⁵⁄³ functions on R³ against every L⁵⁄² test. The new theorem `sc_generic_Lp_weak_subsequence_actual` proves that premise in the pinned Lean development.

First, an arbitrary bounded real linear functional on actual L⁵⁄² is represented by a measurable L⁵⁄³ density. The proof derives the scalar and integrated Clarkson inequalities, obtains a minimizer of the coercive norm-power potential in the complete Lp space, and differentiates it under the integral with an explicit integrable dominator. Both the variational representation and the conjugate exponent integrability are derived, not assumed.

Second, finite-measure regularity and finite unions from a countable basis give indicator approximations in Lp. Rational finite sums and Lp induction yield a countable dense family of actual tests. Uniformly bounded signed Hölder pairings admit a strictly increasing subsequence by compact countable products of bounded scalar values; density extends convergence to all tests, and the variational representation gives the actual measurable limit density.

The existing native direct method then constructs relaxed and fixed-mass Thomas–Fermi minimizers (at or below total positive nuclear charge for the fixed-mass result) without an external compactness or TF-specific existence premise. The composed theorem `actual_ground_scott_with_actual_tf_existence` returns an actual fixed-mass minimizing density at the physical kinetic coefficient and the relative growing-core estimate, with strict positivity when its explicit relative error is less than one.

The physical literature inputs remain explicit: Ivrii inner and outer comparison estimates and their applicability; the actual hydrogen spectral eigenfamily with pointwise density sum, classical two-sided profile and tail; actual physical ground eigenvector and Rayleigh-minimum property; and the specified geometry and scaling. This is not an unconditional Strong Scott theorem or full molecular density positivity.

## Replay

286 modules: 27 local and 259 exact shared sources. 673 distinct named declaration audits, 23 in thirteen added modules. Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
python3 replay.py --preflight
lake exe cache get
python3 replay.py
```

The new 13 modules were freshly replayed in two separate workspaces (6 and 7 modules) against the verified cumulative base. All 26 new Lean object/interface artifacts exactly matched their development builds; prior native project and 5266 stock artifact hashes were rechecked unchanged. The portable preflight checks the exact input inventory, project order, imports and audits, without compilation. Full package checkout revision/source validation was not rerun for this supplement because the full dependency checkout was unavailable. The pinned stock source manifest and lockfile are unchanged. Independent source/scope and artifact review is distinct from compilation.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 673 named audits. [verification.json](verification.json) records scope and replay details.
