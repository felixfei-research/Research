# Low-temperature order and quenched coexistence on the long-range Gaussian Nishimori line

**Felix Dongting Fei**  
December 17, 2026; revised December 24, 2026

**Abstract.** In the one-dimensional long-range Gaussian Ising model on the Nishimori line, the disorder-averaged squared magnetization stays positive in the free-volume limit at low temperature for every \(1<\alpha<2\). This extends the previously known range \(1<\alpha<3/2\) to the previously unresolved range \(3/2\le\alpha<2\). For almost every realization of the couplings, we also construct two spin-flip-related Gibbs measures with spatial magnetizations of opposite sign. The conditional kernels use distance-ordered exterior fields on an almost-sure admissible set.

## Model and results

In a free interval \([n]\), take \(H(s)=-\sum_{i<j}J_{ij}s_i s_j\) at thermal inverse temperature \(\beta\), with independent \(J_{ij}\sim N(4\beta |i-j|^{-\alpha},4|i-j|^{-\alpha})\). We use the same product disorder on the integer line. Angle brackets denote the free-volume Gibbs expectation and \(\mathbb E\) includes disorder when applied to it. Okuyama and Ohzeki [1, Eqs. (1)–(3), Theorems 2–3, §VI] proved low-temperature order for \(1<\alpha<3/2\) and high-temperature absence for \(\alpha>1\). Long-range Gibbs-state conditional-energy frameworks are already available, in particular Read [2, Appendix A, Proposition 3]. The claim here is the specific low-temperature Nishimori coexistence and its jointly controlled distance-ordered tails for almost every fixed disorder, not a first general long-range Gibbs-state construction.

**Theorem 1 (Free-volume order).** For every \(1<\alpha<2\) there is a finite \(\beta_0(\alpha)\) such that every \(\beta\ge\beta_0(\alpha)\) satisfies
\[
 \liminf_{n\to\infty} n^{-2}\sum_{i,j\in[n]}\mathbb E\langle s_i s_j\rangle
 \ \ge\ \left(\frac{(1-2/32)^2}{4}\right)^2>0.
\]
Together with the high-temperature result of [1], this gives a transition in the squared magnetization for this parameter range.

**Theorem 2 (Quenched coexistence).** With the same \(\alpha,\beta\), for almost every \(J\) there are two distinct, spin-flip-related Gibbs measures. Their positive and negative spatial mean magnetizations, respectively, exist almost surely. The Gibbs kernels are defined on the set where exterior fields at all sites converge in symmetric distance-cutoff order. No assertion is made at \(\alpha=2\) or off the Nishimori line, on classification of pure states or deterministic boundary limits. Exterior fields need not converge absolutely.

## The planted representation

Let \(X_i\) be independent uniform signs. Write \(r=|i-j|\); conditionally on \(X\) observe independent \(Y_{ij}=2\beta r^{-\alpha/2}X_iX_j+Z_{ij}\) where the \(Z_{ij}\) are standard normals. The posterior weight of \(s\) has exponent \(\sum_{i<j}2\beta r^{-\alpha/2}Y_{ij}s_i s_j\). Gauging by \(X\), that is, sending \(s_i\) to \(X_i s_i\), gives couplings \(J_{ij}=2r^{-\alpha/2}X_iX_jY_{ij}\). Their conditional law does not depend on \(X\) and is exactly the specified product law. For \(M_{ij}(Y)=\mathbb E[X_iX_j\mid Y]\), with \(M_{ii}=1\), this gives
\[
 \mathbb EM_{ij}^2=\mathbb E[X_iX_jM_{ij}]
 =\mathbb E_J\langle s_i s_j\rangle .
\]
For any estimator \(U\) of signs using the observations, also allowing independent randomization, conditional expectation and Cauchy–Schwarz on pairs and disorder yield
\[
 \mathbb E\left(n^{-1}\sum_i U_iX_i\right)^2
 =\mathbb E\left[n^{-2}\sum_{i,j}U_iU_jM_{ij}\right]
 \le \left(n^{-2}\sum_{i,j}\mathbb E M_{ij}^2\right)^{1/2}.
\]
It is therefore enough to produce an estimator with an all-volume positive overlap-squared lower bound.

## Block construction and all volumes

Set
\[
\begin{gathered}
 L_0=1,\quad b_k=2^{k+12}(k+1)^2,\quad L_{k+1}=b_kL_k,\\
 \eta_k=2^{-k-6},\quad q_k=e^{-10(k+1)^2},\quad e_0=0,\quad e_{k+1}=e_k+\eta_k<1/32.
\end{gathered}
\]
A block of length \(L_k\) is good if the estimator has error fraction at most \(e_k\) up to a common sign. This correcting sign is unique when the block is good. The length-one guess is \(+1\); it is always good. We show that the failure probability at scale \(k\) is at most \(q_k\), using only internal observations of each block, so disjoint children and their goodness events are independent.

In a merge of \(b\le b_k\) full children of length \(l=L_k\), record, for each distinct pair of children, the sign of the sum of \(r^{\alpha/2}Y_{ij}U_iU_j\) over their cross edges. Conditional on truth and the internal child observations the summands are independent Gaussians. For two good children \(A,B\) the mean is \(2\beta(\sum_{i\in A} U_iX_i)(\sum_{j\in B}U_jX_j)\), with sign given by the product of their correcting signs and magnitude at least \(2\beta l^2(1-2e_k)^2\). The variance is at most \(l^2(b_kl)^\alpha\). The conditional wrong-sign probability is thus at most
\[
 \exp\!\left(-c\beta^2 L_k^{2-\alpha}/b_k^\alpha\right)
\]
for a universal \(c>0\). We impose no restriction on edges involving bad children.

Maximize the number of satisfied observed pair signs on the complete graph of children, breaking ties deterministically. If \(B\le\eta_k b\) children are bad and all good-good edges are correct, every maximizing choice exactly aligns all good children up to a common sign. Indeed, let \(m>0\) be the minority number of relative orientations among the \(g=b-B\) good children. Flipping those \(m\) gains \(m(g-m)\) good edges and loses at most \(m B\) edges to bad children. Since \(g-m\ge g/2>B\), this contradicts maximality. A single child needs no merge. On this event the new error fraction is at most \(e_k+B/b\le e_{k+1}\).

For a full merge \(b=b_k\), \(m_k=\eta_k b_k=64(k+1)^2\) is an integer. The binomial union bound and the induction hypothesis give
\[
 \mathbb P(B>\eta_k b_k)\le (e q_k/\eta_k)^{m_k}
 \le e^{-256(k+1)^4}\le q_{k+1}/2,
\]
since \(1-10(k+1)^2+(k+6)\log 2\le-4(k+1)^2\). The other error probability is at most \(b_k^2\exp(-c\beta^2 L_k^{2-\alpha}/b_k^\alpha)\). Here \(\log L_k=(\log 2)k^2/2+O(k\log(k+2))\) and \(\log b_k=O(k+\log(k+2))\). For fixed \(\alpha<2\), \(L_k^{2-\alpha}/b_k^\alpha\) grows faster than \(k^2\). We can choose one finite \(\beta_0(\alpha)\) with
\[
 \beta_0(\alpha)^2\ge
 \sup_{k\ge0}\frac{[2\log b_k+10(k+2)^2+\log 2]b_k^\alpha}{cL_k^{2-\alpha}},
\]
so the other error probability is also at most \(q_{k+1}/2\) at every scale. This closes the induction.

If \(L_k\le n<L_{k+1}\), take \(b=\lfloor n/L_k\rfloor\) and apply the partial merge to the first \(bL_k\ge n/2\) sites. Markov's inequality bounds the bad-count failure by \(q_k/\eta_k\), and the preceding edge bound gives at most \(q_{k+1}/2\) for the second failure. On success the absolute overlap sum on the used sites is at least \((1-2e_{k+1})bL_k\). Give the unused sites one common independent fair sign. Conditional on truth and the observations, averaging over that sign cancels the cross term of the squared overlap and does not reduce the used sum squared. Thus the all-volume liminf of the overlap squared is at least \((1-2/32)^2/4\). The planted bound proves Theorem 1.

## Uniform pairs and a stationary joint law

On a good block use the unique correcting sign as its reference orientation. Let \(p_k\) be the supremum over sites of the probability the block is good and its reference-oriented guess at that site is wrong. At a successful full merge, when the child containing a given site is good, the reference orientations agree at that site on the whole child guess: all good children align and the resulting parent has error fraction less than \(1/2\). Consequently \(p_{k+1}\le p_k+q_k+q_{k+1}\). From \(p_0=0\),
\[
 \mathbb P(U_iU_j\ne X_iX_j)\le q_k+2p_k\le5\sum_{j\ge0}q_j
\]
for every pair in a complete \(L_k\)-block, including sites at its ends. It follows that \(\mathbb E[U_iU_jX_iX_j]\ge a:=1-10\sum_{j\ge0}q_j>0\). Conditioning on observations and applying Cauchy–Schwarz gives \(\mathbb E M_{ij}^2\ge a^2\), and the gauge identity gives the same lower bound for \(\mathbb E_J\langle s_i s_j\rangle\).

Sample all disorder from its product law, sample the spins in \(I_k=[1,L_k]\) from the free conditional Gibbs measure, and extend spins outside independently by fair signs. Average the translated joint laws over reference locations \(t=1,\ldots,L_k\) in the box. These averages are jointly tight, since the disorder marginal stays fixed and the spin factor is compact. Any weak subsequential limit \(P\) is stationary: a unit translation of the average changes expectation of a bounded \(f\) by at most \(2\|f\|_\infty/L_k\). Every fixed finite set of sites is internal to the translated box for all but \(O(1)/L_k\) of the reference locations. Thus spin-flip symmetry, the disorder product marginal and \(\mathbb E_P[s_i s_j]\ge a^2\) for every fixed pair survive in \(P\).

## Product gauge law and exterior fields

In a finite free volume, the transformed internal couplings \(K_{ij}=J_{ij}s_i s_j\) have exactly the original product law. Indeed, use the planted construction, write \(J_{ij}(Y)=2r^{-\alpha/2}Y_{ij}\), and let \(X'\) be conditionally independent of \(X\) given \(Y\), with the same posterior. The joint simulation uses \(J_{ij}=J_{ij}(Y)X_iX_j\) and \(s_i=X_iX'_i\). Therefore \(K_{ij}=J_{ij}(Y)X'_iX'_j\); \((Y,X')\) has the same law as \((Y,X)\). The product law passes to every finite edge collection under \(P\), by bounded continuous tests of the finite gauge map and the vanishing fraction of noninternal translations. The countable family of all \(K\) has the product law.

For each site \(i\), \(\sum_{j\ne i}K_{ij}\) converges almost surely and in \(L^2\) in symmetric distance order: the means are absolutely summable, and the independent centered terms have summable variances for \(\alpha>1\). Countably many sites can be treated simultaneously. Multiplication by \(s_i\) yields convergence of \(\sum_{j\ne i}J_{ij}s_j\). Let \(G(J)\) denote the measurable set on which all these limits exist in this order. It is translation covariant and invariant under changing finitely many spins. It has full spin measure for almost every \(J\) under disintegration of \(P\). For finite \(A\), the kernel \(\gamma_A^J\) on \(G(J)\) fixes exterior spins and assigns \(\sigma_A\) a weight proportional to
\[
 \exp\!\left(\beta\sum_{i<j\in A}J_{ij}\sigma_i\sigma_j+
 \beta\sum_{i\in A}\sigma_i h_i^A\right),\qquad
 h_i^A=\sum_{j\notin A}J_{ij}s_j ,
\]
using the same order. Deleting the finitely many terms in \(A\) and changing spins within \(A\) preserves \(G(J)\).

## Conditional kernels and quenched coexistence

Let \(f\) be a bounded function of \(s_A\); let \(g\) be a bounded continuous cylinder function of the disorder and exterior spins. On placements containing \(A\) the finite-volume DLR identity holds, while other placements contribute vanishing error. Fix a distance cutoff \(R\) large enough to contain \(A\) around each of its sites and disregard placements not containing that neighborhood. For each remaining placement, the expected absolute field error on site \(i\) upon truncating at \(R\) is at most
\[
 \left(\sum_{j:\,|j-i|>R}4|j-i|^{-\alpha}\right)^{1/2}
  +\sum_{j:\,|j-i|>R}4\beta |j-i|^{-\alpha}.
\]
This follows from the finite-volume product gauge law and \(|s_i|=1\), uniformly in \(k\) and placement. Kernel expectations of \(f\) are globally Lipschitz in the max norm of the field, with constant at most \(2\beta |A|\|f\|_\infty\), by the covariance derivative; the bound is independent of the internal couplings. With fixed \(R\), the kernel expectations are bounded continuous cylinders and pass to the weak limit. Taking \(R\to\infty\) and using the almost-sure fields and dominated convergence gives \(\mathbb E_P[gf]=\mathbb E_P[g\gamma_A^J f]\). A monotone-class argument makes this the actual conditional identity given the entire disorder and exterior spins, not only a finite disorder observation. Disintegrating over disorder and using countable generating tests and finite sets \(A\) gives a Gibbs measure \(\mu_J\) on \(G(J)\) for almost every \(J\).

By Birkhoff applied to stationary \(P\), \(M(s)=\lim_{n\to\infty}n^{-1}\sum_{i=1}^n s_i\) exists almost surely. The events \(E_\pm\) on which the limit exists with respective strict sign are shift-invariant and invariant under finite spin changes, hence exterior-measurable for each finite \(A\). The uniform pair bound and bounded convergence give \(\mathbb E_P[M^2]\ge a^2\); spin-flip symmetry implies \(P(E_+)=P(E_-)>0\). Equivariant disintegration of \(P\) (on the intersection of the countably many shifted full-measure sets) implies \(J\mapsto\mu_J(E_+)\) is translation-invariant. The product disorder is mixing: finite edge cylinders become independent under far translates and extend to all square-integrable functions by cylinder approximation. Thus \(\mu_J(E_+)=P(E_+)>0\) almost surely, and likewise for \(E_-\). The two conditional measures \(\mu_J(\cdot\mid E_+)\) and \(\mu_J(\cdot\mid E_-)\) retain the DLR identities because the conditioning events are exterior-measurable. They are spin-flip-related by disintegration of the joint spin-flip symmetry, and are distinct by the sign of their limits. This proves Theorem 2. The construction does not require ergodicity of the joint limit, deterministic boundary convergence, or absolute summability of its exterior fields.

## References

1. M. Okuyama and M. Ohzeki. [Existence of a phase transition in the one-dimensional Ising spin glass model with long-range interactions on the Nishimori line](https://arxiv.org/html/2604.07130v2). J. Phys. A 59 (2026), 305204. [DOI](https://doi.org/10.1088/1751-8121/ae8c95).
2. N. Read. [Complexity as information in spin-glass Gibbs states and metastates: Upper bounds at nonzero temperature and long-range models](https://doi.org/10.1103/PhysRevE.105.054134). Phys. Rev. E 105 (2022), 054134. This concerns Gibbs-state and metastate considerations for long-range models.
3. A. C. D. van Enter and J. L. van Hemmen. [The thermodynamic limit for long-range random systems](https://research.rug.nl/en/publications/the-thermodynamic-limit-for-long-range-random-systems/). J. Stat. Phys. 32 (1983), 141–152. This concerns thermodynamic limits for sufficiently decaying random interactions.
4. E. Abbe and E. Boix. [An information-percolation bound for spin synchronization on general graphs](https://arxiv.org/abs/1806.03227). This provides a complementary information upper-bound approach.
