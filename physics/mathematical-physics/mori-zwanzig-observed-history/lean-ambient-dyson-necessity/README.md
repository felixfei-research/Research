# Theorem 1: all-ambient-data necessity and the raw lift formula

This Lean supplement verifies the whole-space necessity and the reconstruction formula [(R.3) in Theorem 1](../proof.md#2-when-every-datum-works-with-the-original-domain). All-ambient-data solvability of the original Bochner Dyson equation on one positive interval forces the observed projection of the original generator domain to be the whole observed space. The proof constructs a bounded linear lift into the original closed graph. It then gives the unique original integrated path by the lifted initial value, the hidden evolution, and the integrated hidden evolution of the projected lifted output, exactly as in (R.3). It also constructs a bounded linear operator from ambient initial data to the actual closed observed output in L¹.

The auxiliary classical-correction declaration verifies that the lifted initial value plus its integrated hidden evolution lies in the original generator domain and has derivative QL there. The supplement does not prove the converse criteria, the Lumer–Phillips step, or the externally forced orthogonal evolution.

## Replay

Use Lean 4.24.0 and the prepared dependencies pinned in the adjacent [raw-range package](../lean-raw-range-necessity/DEPENDENCIES.txt):

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-ambient-dyson-necessity.sh /absolute/path/to/.lake/packages
```

The verifier checks the compiler revision, dependency revisions, and exact bytes. It rebuilds the unchanged original-domain and Dyson-necessity supplements followed by this source, all in a disposable directory, and checks the two named endpoints.
