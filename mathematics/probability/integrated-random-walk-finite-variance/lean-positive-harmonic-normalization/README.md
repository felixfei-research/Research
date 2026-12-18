# Positive killed-harmonic normalization for integrated random walks

This Lean supplement formalizes the existence, original (h)-normalization, harmonicity and strict positivity of (V) in the finite-variance manuscript's main theorem. The walk uses the real area–velocity update ((a,v)mapsto(a+v+X,v+X)) and strict killing at nonpositive updated height, with the stated first-step convention at the origin. The killed transition and its iterates are actual measure kernels.

The analytic inputs are specified in `KilledEstimates`: the manuscript's free and killed box bounds from concentration and the survival bootstrap, moment bound from its weighted exceptional-endpoint estimate, the compact and summable dyadic defects, and the growth and agreement estimates for (H,h). Positivity also uses the given explicit Kolmogorov profile's positive-sector lower bound. These inputs are not formalized here. The proof derives the shell occupation time sum, integrated absolute summability of the defect, the killed harmonic equation and the (H)-to-(h) comparison. Centering and unit variance yield a positive-mass increment interval bounded away from zero; the constructed reachable windows prove positivity, including at the origin. The survival asymptotic and meander convergence in equation (1) are not included.

Replay with Lean 4.24.0, using the compiled package revisions in the lock:

```sh
bash verify.sh /path/to/.lake/packages
```

The audit reports the exact theorem statements and axiom dependencies.
