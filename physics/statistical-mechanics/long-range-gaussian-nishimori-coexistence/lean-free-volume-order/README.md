# Lean certificate: free-volume Gaussian Nishimori order

This formalizes Theorem 1 of [the paper](../proof.md), for every \(1<\alpha<2\). For sufficiently large inverse temperature, the liminf of the normalized disorder-averaged two-point correlation is at least \(\bigl((1-2/32)^2/4\bigr)^2\).

The endpoint is `NishimoriOrder.nishimori_free_volume_order` in `NashTheorem.lean`. Each unordered edge is counted once in the Hamiltonian, with independent physical couplings of mean \(4\beta |i-j|^{-\alpha}\) and variance \(4|i-j|^{-\alpha}\); the two-point observable is then summed over all ordered site pairs, including the diagonal. The proof constructs the true Gaussian product law, tested posterior identity, measurable recursive estimator, full-level and partial-level probability bounds, arbitrary-volume padding, and the transfer to the Gibbs average. It reuses the separately tracked deterministic alignment theorem in [the original Lean companion](../lean/NishimoriMerge.lean). It does not formalize the quenched DLR coexistence theorem.

## Prepared-cache replay

From this directory, use Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and a **prepared trusted** Lake package directory for the exact [original nine-dependency lock](../lean/lake-manifest.json), with its required compiled Mathlib modules already present. Run:

```sh
LEAN_PACKAGES=/absolute/path/to/prepared/.lake/packages bash verify.sh
```

Set `LEAN_BIN` to the exact compiler if it is not already on your executable path. For a detached copy, set `NISHIMORI_BASE` to the original project’s `lean` directory. The script checks tracked dependency revisions and input bytes, then directly compiles the original merge and new sources in an isolated replay, and checks the named axiom reports. It does not download dependencies, mutate caches, or run Lake. The prepared compiled dependency cache is trusted; the script does not recreate it from upstream source.
