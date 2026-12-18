# Paired compression for the word-pencil argument

This Lean companion verifies the known deterministic paired-compression step of Erdős–Krüger–Nemish [arXiv:1804.11340, Lemma A.7, (A.13)–(A.16)](https://arxiv.org/pdf/1804.11340#page=36), an input to the section “A full transpose identity” of the [Wigner manuscript](https://github.com/felixfei-research/Research/blob/e862130e298024cdbbac76c59f60ad334510b0e8/mathematics/probability/joint-bulk-wigner-polynomial-folding/proof.tex). It constructs the reachable span, then the adjoint-reachable span inside the first compression, preserves every input–output word pairing, and proves that both compressed cyclic spans equal the resulting subspace.

It does not verify (A.17) or (A.18), minimal self-adjoint pencil reconstruction, the full transpose identity, generic irreducibility, or the stochastic Wigner theorem.

Run `lake build` with Lean 4.24.0, then `lake env lean PairedAudit.lean` to inspect both main statements and their axioms.
