# Lean certificate: finite push–pop entropy identity for FA-1f

Companion to Eq. (1) of Felix Dongting Fei, *Local equilibration for the one-dimensional FA-1f model at every vacancy density* (17 December 2026). The certificate verifies the shift contribution for positive finite prefix tables: the pointwise logarithmic ratio, normalization of the last-bit laws, the front mass term, marginal dissipation, conditional entropy increments, and cross entropy. The pop table represents only the leading-vacancy slice of the longer prefix. This is the finite entropy identity, not the stationarity argument, boundary control, or local convergence.

With Elan, run from this directory:

```sh
lake exe cache get
lake build FA1FFrontEntropy
lake env lean Verify.lean
```
