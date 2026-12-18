# Bracket stability of the nodal count

This module formalizes the bracket argument in Part II §4 after (8) of the planar sloshing manuscript at public revision 2ac5c70a. Given pairwise disjoint isolation brackets on the trace domain, uniform error strictly below the margin, strict monotonicity in either orientation on each bracket, and a nonzero margin outside, it constructs a bijection between bracket indices and all zeros of the perturbed trace. Each selected zero lies in its open bracket. It does not establish sloshing regularity, the bracket hypotheses, or the final spectral nodal count.

## Verify

Use Lean 4.24.0 and the checked-in dependency lock:

    lake exe cache get
    bash verify.sh

The verifier checks compiler and dependency pins, builds the module, and audits the named theorem.
