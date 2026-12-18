# Spinful filling-one LLL: finite projected Fourier model

Exact author package for the two named principal results in the finite Fourier
model of the published proof (paper source blob
`4b1af194be71d1c7783c81c34b4bc2d962a0bf07` at public
`750419e4dda5cb46c406c175716e663957a95d81`).

- `LLLCharge.actual_LLL_charge_activation`: for some positive `κ,c`, at
  sufficiently large square integral flux `M`, every normalized
  antisymmetric two-spin `N`-particle state has positive nonscalar Fourier
  Coulomb expectation at least `c |N-M|` for `1 ≤ |N-M| ≤ κ M`.
- `LLLCharge.actual_explicit_projected_pair_ground_gap`: strictly positive
  centered ground-energy second difference for the directly defined finite
  Fourier pair form, taking the variational infimum over the full finite
  antisymmetric two-spin space. The pair form sums the nonzero reciprocal
  lattice weights times the squared projected density with its one-body
  self term subtracted.
- `LLLCharge.actual_physical_pair_decomposition` derives the identity
  `F+bN²-dN` on normalized states, with exact lattice sums defining the
  nonnegative scalar-class coefficient `b` and the self coefficient `d`.
  The `actual_projected_LLL_ground_gap` statement for symbolic coefficients
  is used in this proof. The normalized polarized Slater determinant realizes
  exactly zero `F` at filling one.
- The code proves the finite projected Fourier model result. It does not
  separately derive a continuum-to-LLL projection or the physical
  cyclotron form factor from a continuum Hamiltonian. No neutral gap is
  asserted.

The exact 85 authored sources were checked cumulatively in native Lean
4.24.0 (compiler `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, complete dependency lock
included). The terminal signatures and their axiom closures are checked by
`VerifyLLL.lean`. Author cumulative evidence is not an independent replay,
and the whole standalone wrapper has not been exercised from scratch.

To replay from pinned, prepared official dependency artifacts (including
the Mathlib modules imported by the two public providers and by these
sources), use:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh \
  /absolute/path/to/.lake/packages /absolute/path/to/official/Research-checkout
```

The official checkout must contain the pinned commit in
`PUBLIC-DEPENDENCIES.tsv`; the wrapper extracts and checks only the named
public source blobs, not their compiled artifacts. It compiles both providers
and the 85 frozen files in an isolated temporary output, with no source or
cache edits. There is no network/download step. `MATH-CHECKPOINT.sha256`
records the exact cumulative proof-source hashes; `SHA256SUMS` additionally
freezes the audit, wrapper, documentation, and toolchain lock.
