# Positive Hermite steering

This module verifies the deterministic polynomial steering used in “Return, discrete transfer and conditional tightness,” public 4ef1451740100bdfba2d49821ec3f70f6d35ca04 (proof.md blob 423c6787b291deab6cda1db39fd21e54d227d05a). It constructs a cubic Hermite interpolant for positive endpoint heights and arbitrary endpoint velocities, then adds a nonnegative multiple of the quartic endpoint-vanishing bump to make the entire trace positive without changing either endpoint jet. It does not establish Lévy support, persistence, or meander convergence.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits the named theorem.
