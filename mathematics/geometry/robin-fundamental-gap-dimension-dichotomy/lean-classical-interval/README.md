# Classical Robin interval eigenvalues and gap

This Lean package verifies the interval comparison used in the capsule section
of “Robin fundamental gap dimension dichotomy” (manuscript proof blob
`4305eeda2cc9bc45cf53c2bc9a7f7e50f39fd912`). For every real length D > 0
and finite Robin parameter β ≥ 0 it constructs and orders the first two
classical eigenvalues and proves simplicity. With a = D/2 and η = aβ, the
two eigenvalues are r₀²/a² and r₁²/a², with r₀ tan r₀ = η and
−r₁ cot r₁ = η at positive η. The squared-root derivatives are
2rᵢ²/(rᵢ² + η + η²); the gap strictly increases in β on [0, ∞).
At β = 0 the modes come from roots 0 and π/2 and the gap is π²/D².

The statement concerns the one-dimensional classical twice continuously
differentiable boundary problem, not an identification with a weak Sobolev
spectrum, a capsule or higher-dimensional domain limit, or a multidimensional
spectral comparison. The prior finite cross-section ratio package is separate.

With the exact locked dependencies already prepared, run
`LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages`.
The script checks hashes, the full Lean commit, and all nine clean dependency
revisions, then compiles in isolated temporary output and prints six audits.
Author evidence is a cumulative native compile of all nine proof modules;
the terminal audit separately ran on those exact modules, not on a second
fresh end-to-end build of this wrapper.
