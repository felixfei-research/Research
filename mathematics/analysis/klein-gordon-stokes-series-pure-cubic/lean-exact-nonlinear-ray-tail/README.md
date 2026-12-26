# Exact nonlinear Borel ray-tail split and known-history Volterra forcing for Klein–Gordon

This source-only supplement extends the [full nonlinear integral germ and linear ray step](../lean-full-nonlinear-integral-germ/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). The earlier packages and manuscript remain unchanged.

The actual Wiener multiplication is commutative and associative by density of the finite Laurent vectors and continuity. Causal Bochner convolution is defined on bounded-integrable inputs and is associative, including inputs with compact-support cutoff jumps. Its support properties give the exact difference of every j-fold convolution on a new interval ending at twice the old history length: the difference is j times convolution of the input difference with the known old (j−1)-fold. No Taylor approximation is used.

The actual fold equals a finite positive Volterra integral; explicit integration derives its factorial bound. Exponential coefficient growth therefore gives absolute convergence of the entire nonlinear source and its derivative kernel. Dominated convergence justifies exchanging the full infinite power series with the true Bochner integral. For inputs agreeing through a, on a ≤ t ≤ 2a the difference of their complete nonlinear sources is the Volterra integral of their input difference against the old-data derivative kernel.

The scaled input f(t)=p U(tp) identifies every real-ray fold with p times the genuine complex Borel straight-segment fold; full odd-power source alignment follows by the exact index shift. Choosing the history g=f·1_{s≤a} gives the explicit known forcing N(g) and derivative kernel K_g. The kernel's linear vanishing at zero is derived from the factorial estimate. The complete nonlinear source equals N(g)(t) plus the integral of f(s) convolved with K_g(t−s) on [a,t]. The cutoff endpoint does not affect Lebesgue integration.

The earlier linear Volterra existence theorem is conditional on continuity of its forcing and kernel and its explicit norm inequality. This supplement determines those quantities and their size, but does not yet prove their continuity and compose a full nonlinear local solution, global or holomorphic continuation, actual near-pole modulus and endpoint estimates, the Stokes jump, or the breather implication. The full Stokes-series conjecture remains outside this formal scope.

## Replay

Twenty-nine modules: eight new and twenty-one byte-identical shared references. Eighty distinct explicit audits, fifteen new. Use Python 3, Git, Lean 4.24.0 and the pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned dependency sources and 136 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Thirteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. The default per-process memory limit is 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 80 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
