# Physical Strong Scott comparison with conditional Thomas–Fermi existence via the direct method

This source-only supplement extends [the derived Thomas–Fermi variational Euler equation](../lean-ivrii-tf-variational-comparison/README.md) for the [paper](../pointwise-strong-scott-coulomb-core.pdf). The manuscript and prior packages are unchanged.

This supplement formalizes the physical Thomas–Fermi direct method conditional on GenericLpWeakSubsequence: a bounded sequence of measurable real L5/3 functions on R³ has a strictly increasing subsequence converging to a measurable L5/3 function against all L5/2 tests. This generic functional-analysis compactness statement remains an explicit external input. The supplement derives mass saturation of an actual relaxed mass minimizer at or below total nuclear charge via the diffuse Coulomb probe; physical energy lower semicontinuity through actual kinetic Young support, pointwise screening and local strong test convergence, local Hartree convergence and exhaustion, and nuclear attraction continuity; feasibility of weak limits including L1 mass bound; a finite infimum and a uniformly kinetic-bounded minimizing sequence; relaxed and fixed-mass minimizers from generic compactness. The composed theorem actual_ground_scott_from_generic_weak_subsequence returns a fixed-mass minimizing density at the physical kinetic coefficient and the relative growing-core bound with strict positivity when its error is below one, conditional on cited Ivrii inner and outer comparisons, their applicability, an actual hydrogen spectral eigenfamily with pointwise density sum, classical two-sided profile and tail, actual ground eigenvector and Rayleigh minimum, and stated geometric and scaling hypotheses. No Thomas–Fermi-specific existence, Euler, mass-saturation or lower-semicontinuity hypothesis remains. Generic weak compactness and physical literature inputs are not formalized here. This is not unconditional Strong Scott or full molecular density positivity.

## Replay

273 modules: 14 new and 259 exact shared sources. 650 distinct named declaration audits, 38 new. Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
python3 replay.py --preflight
lake exe cache get
python3 replay.py
```

The preflight checks the exact project input inventory and import order without compilation. The 14 new modules were freshly replayed in three separate workspaces (6, 4, 4 modules) against the verified cumulative base; all 28 new Lean object/interface artifacts exactly matched their development builds. Prior project source/object and 5266 stock artifact hashes were rechecked unchanged. Independent source/scope and artifact review does not mean a second complete native compilation.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 650 named audits. [verification.json](verification.json) records scope and replay details.
