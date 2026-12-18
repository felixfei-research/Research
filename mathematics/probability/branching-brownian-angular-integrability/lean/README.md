# Finite subtree split and selected-subtree domination

This module formalizes the finite-family argument in “The divergent critical test” of the branching Brownian angular integrability manuscript at b092a478a8f2c462f52a0bec98bf308b877e117c (proof.md blob b1c46302b1410527eda86d510d63b96f140189cc). It proves the exact additive and derivative splits for shifted children, and selected-subtree domination of the limit given the stated pointwise additive and derivative limits and nonnegative limiting derivative weights. The child sets may vary with time. The module proves no branching Brownian limit, Markov property, probabilistic or angular statement.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits both named theorems.
