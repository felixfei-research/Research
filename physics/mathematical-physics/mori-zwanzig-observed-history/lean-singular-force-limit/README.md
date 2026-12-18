# Uniform limits of the initialized orthogonal histories

This Lean supplement proves both displayed limits in (H.8), §4.4 of
[the manuscript](../proof.md), in contractive ambient normalization
and with finite-dimensional observations. The actual minimal hidden
operator is the closure of the original compressed operator and is
assumed to generate the specified semigroup.

On each full finite time interval, the hidden feedback orbit converges
uniformly to the minimal orbit. The initialized observed readout, scaled
by the friction and integrated once in time, converges uniformly in
the resolvent coordinate of the extrapolation space:
(B=(1-L)^{-1}), with original-space inclusion by (B) and limiting
force ((B-I)Jw-B(w-g)). Both limits use the same actual feedback orbit
and readout.

The proof derives the initialized Laplace graph from the original
feedback equation, proves the strong resolvent limit on the original
compression core and extends it by density. An elementary bounded
variation argument along generator-domain orbits gives compact-time
uniform convergence; no Trotter–Kato theorem is assumed. This supplement
does not include the separate time-distribution formulation or assert
unrestricted observation spaces.

`UPSTREAM.tsv` pins unchanged predecessor sources by Git blob at the
official `felixfei-research/Research` commit
`2a10be219ba7ad7548147d3bee05e723588f9676`. With Lean 4.24.0 and prepared
dependencies at the commits listed in `DEPENDENCIES.txt`:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh \
  /absolute/path/to/official/mori-zwanzig-observed-history \
  /absolute/path/to/.lake/packages
```

By default the runner builds the local dependency closure serially in
disposable scratch. To reuse already built exact predecessors, set
`MZ_PREBUILT_PATH` to their colon-separated roots. In either case it checks
all predecessor source hashes, rebuilds the new modules, and audits the
original theorem statement and axioms.
