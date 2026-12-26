# Physical inner-solution matching and Stokes series for Klein–Gordon

This source-only supplement extends [the absolute Stokes-series formula for canonical Borel sums](../lean-absolute-stokes-borel-formula/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). Prior packages and manuscript are unchanged.

For the original normalized analytic odd coefficient envelope, actual Wiener Borel–Laplace integration differentiates twice and transforms the full analytic nonlinear source. The physical-axis Borel solutions satisfy the original oscillatory inner equation, Laurent normalization and odd sine symmetry. Exact central Euler and noncentral sine Green inverses, all-orders nonlinear difference and leading cubic linearization give a quantitative weighted contraction and tail uniqueness. Explicit original z-coordinate and sine-weighted adapters plus the actual common GGSZ bank convex domain, same-bank infinite-ray gluing and holomorphic identity identify the canonical Borel branches with profiles satisfying the external GGSZ Theorem 3.3 analytic equation and normalized bounds. The absolute original Stokes series and scaled difference formula follow for those external profiles. GGSZ existence and Wiener interpretation of its external construction remain external; no pure-cubic nonvanishing or breather-exclusion result is asserted.

The original external source is Gomide, Guardia, Seara and Zeng, [On small breathers of nonlinear Klein–Gordon equations via exponentially small homoclinic splitting](https://arxiv.org/abs/2107.14566), Theorem 3.3(1), equations (3.9)–(3.13). Its existence and analytic function-space construction are external; the explicit profile interface retains these assumptions. The source includes the exact sine-to-bilateral Wiener norm identity, weighted sine estimate adapter, signed coordinate pullback, all-mode decay uniqueness, and analytic matching. No proof of nonzero pure-cubic coefficient or breather exclusion is included in this supplement.

## Replay

163 modules: 28 new and 135 byte-identical shared references. 278 distinct explicit audits, 43 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 137 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Sixteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 278 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
