# Physical shifted ionic fibre and Bochner tagged kinetic graph

This source-only supplement extends [the scaled tagged equation package](../lean-scaled-tagged-equation/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). Prior packages and manuscript are unchanged.

Every ionic permutation extends to the full particle system fixing the tag. The explicit spin-label selection preserves the summed squared norms and commutes with ionic exchanges. Bounded complex coefficient maps commute with the actual Fourier unitary and preserve the free kinetic graph. For almost every physical tag coordinate and each tag-spin label the actual full fermionic field yields a true ionic fermionic L² fibre. The jointly scaled molecular graph and Rayleigh bound transfer under the affine unitary. The translated scaled ionic offset is positive self-adjoint on the true restricted ionic spin/spatial Hilbert domain, under the original full-system normalized Rayleigh lower bound and nonnegative nuclear charges. The actual almost-everywhere spin-resolved shifted ionic graph and its operator action equal the corresponding product-space offset L² field. Product L² currying yields a strongly measurable spectator-Hilbert-valued tag field with an exact linear isometry, through compact smooth density and Fubini subsequences. Smooth compact physical fields give actual C² compactly supported Hilbert-valued tag fields; the differentiation proof uses a compactly supported difference-quotient bound and dominated convergence. Their classical negative tag Laplacian equals the curried actual component Laplacian, and graph density and closedness give the genuine Bochner tag free kinetic graph on the entire full physical H² domain. The joint projected or ambient Bochner equation, cutoff preservation and complete local regularity/force estimate assembly, physical density scaling and normalization, raw Ivrii/Thomas–Fermi B4 and model-density interfaces remain outside this verification. This is not the full unconditional Strong Scott theorem.

The ionic fibre graph and the Bochner tag-space free graph are proved separately for the actual physical domains. Their joint operator-field equation is not asserted here.

## Replay

139 modules: 13 new and 126 byte-identical shared sources. 385 distinct explicit declaration audits, 32 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks exact source order, fingerprints, package revisions and 137 toolchain modules. It constructs fresh project objects in an isolated temporary workspace and rebuilds sixteen pinned dependency sources, plus missing cache objects if needed. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 385 audits with only the standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
