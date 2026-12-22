# Minty quarter-turn rigidity in Lean 4

This is the analytic rigidity step in Section 5 of the [paper](../symplectic-polar-ehz-capacity-equality.pdf), not a formalization of the full capacity equality theorem.

For a real degree-two homogeneous potential with represented real Fréchet gradient $P$, assume the Minty law $P(a(1+i)x)=aP(x)+ai(x-P(x))$ for a real $a$ with $2a^2=1$. The proof shows that $P$ agrees with a real-linear map $A$. The associated real inner-product form is symmetric, $A(ix)+iA(x)=ix$, and the potential equals $\operatorname{Re}\langle Ax,x\rangle/2$. The proof does not assume differentiability of $P$.

- [Lean source](EHZQuarterTurnRigidity.lean)
- [Verified statements and dependencies](verification.json)

To replay, use Lean **4.24.0** and a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). In that checkout, run:

```sh
lake env lean /absolute/path/to/EHZQuarterTurnRigidity.lean
```

The four axiom audits at the end of the file report only `propext`, `Classical.choice`, and `Quot.sound`.
