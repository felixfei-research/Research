# Entropy-continuous convex quantum families admit a common all-temperature Hamiltonian

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** On a trace-norm closed convex set of quantum states with finite continuous von Neumann entropy, we construct a common positive Hamiltonian whose Gibbs trace is finite at every positive inverse temperature and whose mean energy is bounded and continuous on the set. Relative entropy to the corresponding Gibbs state is finite, bounded, and continuous on the family. This proves the two equivalent conjectures posed by Shirokov without assuming that the states commute.

## 1. The original questions and the result

M. E. Shirokov, [arXiv:1201.1093v1, §3, Conjectures 1 and 2](https://arxiv.org/pdf/1201.1093v1#page=4), asks whether any closed convex set of states with continuous finite von Neumann entropy lies in a single bounded-energy set for a positive Hamiltonian whose Gibbs trace is finite at every positive inverse temperature. He also asks the equivalent relative-entropy question (PDF p. 5).

Let \(A\) be a nonempty trace-norm closed convex set of density operators on a separable complex Hilbert space \(H\), and let \(S(\rho)=-\operatorname{Tr}\rho\log\rho\) be finite and trace-norm continuous on \(A\). There is a positive self-adjoint \(H_*\) on \(H\) such that
$$
 \operatorname{Tr}e^{-aH_*}<\infty\quad(a>0),\qquad
 \sup_{\rho\in A}\operatorname{Tr}(H_*\rho)<\infty.
$$
In fact \(\rho\mapsto\operatorname{Tr}(H_*\rho)\) is trace-norm continuous on \(A\). Energy of an unbounded positive operator always means the nonnegative quadratic-form expectation, equivalently the increasing spectral-truncation limit. Thus the faithful state \(\sigma=e^{-H_*}/\operatorname{Tr}e^{-H_*}\) makes \(D(\rho\|\sigma)\) finite, continuous and bounded on \(A\), by the Gibbs identity. This gives both numbered conjectures without a commutativity, finite-rank, fixed spectral basis, or parametrization assumption. The converse entropy-continuity implication under the all-temperature energy hypothesis is the pre-existing direction in the source §1.

## 2. Compactness and a uniform entropy tail on arbitrary finite-rank compressions

We use Shirokov's old finite-temperature energy theorem [Entropic characteristics of subsets of states, quant-ph/0510073, Corollary 5](https://arxiv.org/pdf/quant-ph/0510073#page=28): bounded entropy on a convex set of states yields relative trace-norm compactness and a common positive energy bound for some Hamiltonian \(H_0\) with \(\operatorname{Tr}e^{-a_0H_0}<\infty\) for at least one \(a_0>0\). This must not be confused with the desired every-temperature conclusion.

First entropy is bounded on \(A\). Otherwise choose \(\rho_j\in A\) with \(S(\rho_j)>j2^j\). The state \(\rho=\sum_{j\ge1}2^{-j}\rho_j\) belongs to \(A\) by closedness (fill truncated sums using one fixed state of A). For each finite truncation concavity applied to the exact full mixture with its normalized remainder gives \(S(\rho)\ge\sum_{j\le m}2^{-j}S(\rho_j)\), contradicting finiteness. Thus \(A\) is compact by the old theorem. If \(H\) is finite-dimensional the conclusion is immediate, so suppose it is infinite-dimensional.

Fix any increasing exhaustive finite-rank orthogonal projections \(P_n\to I\) strongly. Write \(Q_n=I-P_n\). For a positive contraction \(X\) put \(s(X)=\operatorname{Tr}(-X\log X)\) with \(s(0)=0\) (it is not the homogeneous extension of entropy). For \(\rho\in A\) the functions
$$
 \rho\longmapsto s(P_n\rho P_n)+\operatorname{Tr} P_n\rho
$$
are continuous, nondecreasing in \(n\), and converge pointwise to \(S(\rho)+1\). Indeed the individual eigenvalues of the finite compressions (zeros appended) are nondecreasing by interlacing and converge to those of \(\rho\) by norm convergence of the compressions. The scalar \(x\mapsto-x\log x+x\) is increasing and continuous on [0,1], so the assertions about the corrected trace follow by summation and monotone convergence. Dini's lemma gives uniform convergence on A; also \(\operatorname{Tr}(Q_n\rho)\to0\) uniformly by Dini applied to \(\operatorname{Tr}(P_n\rho)\). Hence \(s(P_n\rho P_n)\to S(\rho)\) uniformly.

The two-block pinch obeys
$$
 s(P_n\rho P_n)+s(Q_n\rho Q_n)\le S(\rho)+h_2(\operatorname{Tr}Q_n\rho).
$$
For this, the isometry \(x\mapsto P_nx\otimes e_1+Q_nx\otimes e_2\) sends \(\rho\) to a joint state with entropy \(S(\rho)\); its marginals are the pinched state and the two-point distribution of block weights, respectively. The entropy triangle inequality gives the displayed comparison (the binary marginal has finite entropy). Consequently
$$
 \epsilon_n:=\sup_{\rho\in A}\big(s(Q_n\rho Q_n)+\operatorname{Tr}Q_n\rho\big)\longrightarrow 0.
$$
This step does not diagonalize all states in a common basis. The corrected trace also shows that whenever \(E\le Q_n\) is a finite-rank projection, \(s(E\rho E)+\operatorname{Tr}(E\rho)\le s(Q_n\rho Q_n)+\operatorname{Tr}(Q_n\rho)\), again by eigenvalue interlacing. No false operator monotonicity of \(-x\log x\) is being used.

## 3. A compact, entropy-bounded auxiliary family

Pass to a strictly increasing subsequence \(n_j\) with \(\epsilon_{n_j}\le 2^{-j^2}\) and set \(E_1=P_{n_1}\), \(E_j=P_{n_j}-P_{n_{j-1}}\) for \(j\ge2\). These finite-rank orthogonal blocks sum strongly to \(I\). Denote \(R_j(\rho)=E_j\rho E_j\). The series \(T(\rho)=\bigoplus_{j\ge1}jR_j(\rho)\) converges in trace norm uniformly on \(A\), since for \(j\ge2\) the \(j\)-th block trace is bounded by \(j\epsilon_{n_{j-1}}\). It defines a continuous affine map on \(A\). Let \(C\ge1\) with \(C>\sup_A\operatorname{Tr}T\), and in \(H\oplus\mathbb C\) define the states
$$
 \widetilde\rho = C^{-1}T(\rho)\oplus(1-C^{-1}\operatorname{Tr}T(\rho)).
$$
Their image family is compact and convex, hence already closed. There is no need to infer uniform entropy under taking a separate closure.

Their entropy is bounded. The vacuum contribution is \(\le 1/e\). On the \(j\)-th block, scaling gives
$$
 s(jR_j/C)= (j/C)s(R_j)+(j/C)\log(C/j)\operatorname{Tr}R_j
       \le (j/C)\big(s(R_j)+(\log C)\operatorname{Tr}R_j\big).
$$
Every normalized block is a positive contraction so its entropy is nonnegative, and the bound is summable uniformly by the tail construction and the bounded first-block term. Summing by spectral union gives the asserted entropy bound. Apply the old theorem to this auxiliary convex set: some positive \(H_0\) on \(H\oplus\mathbb C\) and \(a_0>0\) satisfy \(\operatorname{Tr}e^{-a_0H_0}<\infty\) and \(\sup_A\operatorname{Tr}(H_0\widetilde\rho)\le L<\infty\).

## 4. Compress the quadratic form on its effective supports and raise the energies

Let \(F_j\subseteq E_jH\) be the linear span of all ranges of \(R_j(\rho)\), \(\rho\in A\). It is finite-dimensional. A finite list \(\rho^{(1)},\ldots,\rho^{(m_j)}\in A\) already spans \(F_j\) by their block ranges. Their block average is strictly positive on \(F_j\) (the kernel of a sum of positive operators is the intersection of the kernels), so it dominates a positive multiple of \(I\) on \(F_j\). The bound on \(\operatorname{Tr}(H_0\widetilde\rho)\) implies finite \(H_0\) form-expectation for this positive average, by restricting the block decomposition of \(\widetilde\rho\) to \(j\) and using form positivity. Thus all of \(F_j\), embedded in \(H\oplus\mathbb C\), lies in the quadratic-form domain of \(H_0\), including cases where \(E_jH\) itself does not. Set \(K_j\) to be the finite positive form compression to \(F_j\). Skip empty \(F_j\). By orthogonal summation of the positive form contributions,
$$
 \sum_j j\,\operatorname{Tr}_{F_j}(K_j R_j(\rho))\le CL.
$$
One may first prove the identity for each finite-rank block by diagonalizing that block; for the infinite sum use spectral truncations of \(H_0\) and monotone convergence, because the input in the enlarged space is block diagonal, with a nonnegative extra vacuum term.

If \(v\) is a unit eigenvector of \(K_j\) with eigenvalue \(\kappa\) then \(\kappa\) equals its \(H_0\) form-expectation. Scalar Jensen for the spectral measure of \(H_0\) at \(v\) gives \(e^{-a_0\kappa}\le\langle v,e^{-a_0H_0}v\rangle\). The union of these finite orthonormal eigenbases over \(j\) is orthonormal, so
$$
 \sum_j\operatorname{Tr}_{F_j} e^{-a_0K_j}
 \le\operatorname{Tr}_{H\oplus\mathbb C} e^{-a_0H_0}<\infty .
$$
This is a scalar spectral argument, not a claim of operator convexity of the exponential.

Let \(F=\bigoplus_j F_j\) (closed orthogonal sum). Every \(\rho\in A\) is supported on \(F\): a vector in \(E_jH\) perpendicular to \(F_j\) has zero quadratic expectation for \(\rho\) and hence lies in ker \(\rho\) by positivity. The closed span of these orthogonal complements is \(F^\perp\). On \(F\) set \(H_*\) to the self-adjoint nonnegative direct sum \(\bigoplus_j\sqrt j\,K_j\). On \(F^\perp\), choose any orthonormal basis and assign energies \(k^2\) on successive basis vectors (or the finite version); these modes have zero occupation on \(A\). For each \(a>0\), eventually \(a\sqrt j\ge a_0\), so the tail Gibbs trace on \(F\) is bounded by the old summable trace; the first finitely many blocks and \(F^\perp\) Gibbs trace are finite as well. This gives every-temperature Gibbs integrability.

The energy on \(A\) is the sum of the block energies with coefficients \(\sqrt j\). Its tails for \(j>J\) are bounded uniformly by \(CL/\sqrt J\), by the bound with coefficient \(j\). Finite-block energy sums are trace-norm continuous, thus the full energy is continuous and bounded. The smaller final factor \(\sqrt j\), instead of reusing \(j\), is what supplies energy continuity without assuming it for \(H_0\). Finally \(D(\rho\|\sigma)=-S(\rho)+\operatorname{Tr}(H_*\rho)+\log\operatorname{Tr}e^{-H_*}\) for the above Gibbs \(\sigma\) by spectral truncation and finiteness of both terms, proving the second statement.

## 5. Prior scope

The source's Proposition 1 already uses slowly increasing coordinate weights in the commutative reading and Proposition 2 treats commuting families, finite convex hulls, and specified finite-dimensional-source images. The finite-temperature energy and compactness statement is Shirokov's older Corollary 5, not new here. [Shirokov, arXiv:2205.09108v2, §5.2, Corollary 5B](https://arxiv.org/pdf/2205.09108v2#page=27), equations (48), (100)–(101), already gives uniformly small homogeneous entropy of the compressed tail along an entropy-convergent sequence, in particular with fixed increasing finite-rank projections converging strongly to the identity. On a compact entropy-continuous \(A\), if uniform smallness failed, a convergent subsequence of offending states would be entropy-convergent; applying Corollary 5B to it with these fixed projections rules out the offending tail indices tending to infinity. The difference between the extensions is \(s(X)-S_{\rm hom}(X)=-\operatorname{Tr}(X)\log\operatorname{Tr}(X)\), which tends uniformly to zero by uniform trace tail on the compact set. Thus the uniform tail conclusion of §2 is already an implication of this result; the Araki–Lieb argument above is an alternative proof, not a new tail theorem.

[Shirokov, arXiv:quant-ph/0510073v2, Proposition 4(i)–(iii)](https://arxiv.org/pdf/quant-ph/0510073v2#page=18) already establishes equivalence, on closed sets, between an all-temperature Gibbs energy envelope, continuous ordinary entropy together with continuous bounded relative entropy to a common state, and continuous bounded energy for a finite-critical-temperature Hamiltonian. Its proof already uses Dini and increasing spectral weights; in particular one can choose continuous energy also in the all-temperature envelope. The two original conjectures therefore ask for equivalent properties, not two independent advances. [Shirokov, arXiv:0904.1963](https://arxiv.org/abs/0904.1963) develops local entropy-continuity criteria; [arXiv:1002.0230](https://arxiv.org/abs/1002.0230) concerns output entropy and is cited by the source for weighted/Dini ideas. The FA-property in [arXiv:2103.09626](https://arxiv.org/abs/2103.09626) uses the stronger distinct quantitative condition \(\lim_{\beta\downarrow0}(\operatorname{Tr}e^{-\beta H})^\beta=1\), not merely all-temperature trace finiteness.

The asserted new implication is that ordinary entropy continuity alone on the full closed convex noncommuting family yields the Hamiltonian in the older equivalence. The argument weights full finite matrix blocks (not their diagonal probabilities), applies the old Corollary 5 to the resulting auxiliary convex state family, and compresses the resulting form to the effective occupied block supports, with the scalar Jensen trace estimate of §4. The relative-entropy conclusion then follows by the Gibbs identity.
