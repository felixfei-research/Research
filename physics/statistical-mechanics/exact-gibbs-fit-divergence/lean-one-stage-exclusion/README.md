# A single constructed Gibbs fitting stage

This Lean development verifies the finite-stage mechanism in §3 of [Exact Gibbs interaction fits can diverge at any prescribed rate](../proof.md) by Felix Dongting Fei. For a fitting space of observables of range strictly smaller than the new bond length, it starts with the specified positive bond perturbation and constructs the added all-plus word penalty. It chooses its word length after obtaining a strict base pressure gap. For every chosen radius parameter M > 0, an exact minimizer exists in the resulting expanded fitting space, and **every** exact minimizer is at physical-equivalence quotient distance greater than 2M from the base interaction. The probability target in the formal statement is the full-support block-marginal profile selected as a common limit of the actual periodic finite Gibbs laws across all finite widths.

The pressure is the literal Bernoulli-normalized thermodynamic pressure; the proof derives its finite periodic comparison and uses normalized finite Gibbs weights. The original cardinality-weighted absolutely summable interaction norm is used in the quotient, not merely a norm on one set of fitting coordinates. The proof derives the single-site bound over all physically equivalent representatives, the exact signed detector, the strict compact strip gap, and the rare-word pressure comparison.

The theorem is one constructed expansion stage only. It does not identify the selected block profile with a separately defined two-sided DLR measure; it does not prove cylinder-neighborhood stability, simultaneous stages or the full divergence theorem in §4, or nonconvergence under unmodified standard range truncations.

## Replay

The prepared verifier reuses the exact [optimizer](https://github.com/felixfei-research/Research/tree/3e34b5f558e4bbec490b0977f3d6a1286fe5d190/physics/statistical-mechanics/exact-gibbs-fit-divergence/lean-finite-range-optimizer), [uniqueness](https://github.com/felixfei-research/Research/tree/3e34b5f558e4bbec490b0977f3d6a1286fe5d190/physics/statistical-mechanics/exact-gibbs-fit-divergence/lean-finite-range-uniqueness), and [flip-detector](https://github.com/felixfei-research/Research/tree/3e34b5f558e4bbec490b0977f3d6a1286fe5d190/physics/statistical-mechanics/exact-gibbs-fit-divergence/lean) source bytes. It checks the exact compiler, prepared locked dependency revisions, source hashes, and the five mandatory named stage audits. Only the project files are compiled serially in disposable output; no installation or shared dependency-cache build is performed.

```sh
GIBBS_EXISTENCE_DIR=/path/to/lean-finite-range-optimizer \
GIBBS_UNIQUENESS_DIR=/path/to/lean-finite-range-uniqueness \
GIBBS_FLIP_DIR=/path/to/lean \
LEAN_BIN=/absolute/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages \
bash verify-one-stage.sh
```
