# Positive block pole clusters

This Lean supplement formalizes the finite-block pole-cluster statement (P.15)
in §7.4 of the [manuscript](../proof.md). It uses the actual compressed
continuous contraction semigroup and its Bochner Laplace symbol, the stated
exponential decay and Lipschitz bounds, and the exact rational finite-block
symbol of (P.13) with (T=Nh).

At any singular imaginary-axis point (i\omega), the original inverse has
a simple pole with nonzero positive semidefinite residue and residue range
equal to the response kernel. The original determinant's zero order is
the rank of that residue. For all sufficiently small positive (h) and
sufficiently large (T), the approximate determinant has exactly that
many zeros counted with multiplicity inside a disk of radius
(D(T^{-2}+\sqrt h)) about (i\omega-1/T), and no further zeros in a
fixed surrounding local disk (in shifted coordinates). The sum of the
actual matrix Laurent residues in the cluster differs from the original
residue by at most a constant times (T^{-2}+\sqrt h) in the induced
Euclidean operator norm. On any compact subset of
(\operatorname{Re}z>-\gamma/4) where the original determinant is
nonzero, the approximate determinant is eventually nonzero throughout.
In particular the radius is (O(T^{-2})) if (h=O(T^{-4})).

The multiplicity is the order of the **determinant zero**. No simplicity,
individual residue positivity, or assertion that approximate poles lie
on the imaginary axis or on a real line is made. The result is local at
a given frequency; it does not count all poles on the whole axis under
(P.1).

## Replay

Use Lean 4.24.0 (exact compiler Git revision checked by the script),
Git, Python 3 and the prepared compiled packages at the revisions in
the original residue supplement's `lake-manifest.json`.
Set `P15_PUBLIC_CHECKOUT` to a Git checkout containing the immutable
public dependency revision `76b8736f1d5ea007e445a5637d63eb982ca035a9`
and `P15_PACKAGES_DIR` to the prepared dependency directory containing
the nine Git packages with their compiled `.lake/build/lib/lean` trees.
The script extracts only the verified source dependencies via Git, checks
their blob IDs and the nine package revisions, then builds them and the
new sources in a disposable directory. It does not build, install,
download, or mutate those package caches or either checkout.
Run:

```sh
bash verify-pole-cluster.sh
```

The terminal audit is `VerifyPoleCluster.lean`.
