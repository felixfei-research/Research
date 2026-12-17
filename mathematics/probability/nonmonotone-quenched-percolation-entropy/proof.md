# Opening bonds lowers quenched entropy in a jointly ergodic coupling

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** Opening edges can reduce the asymptotic entropy rate of a delayed random walk in a fixed environment. For every positive factor we construct an invariant and ergodic pair of nested percolations on the same Cayley graph. The upper percolation is connected and all open clusters of both percolations are infinite. With positive probability at the root, the upper quenched entropy rate is smaller than the prescribed factor times the strictly positive lower rate. This refutes the rooted comparison in Benjamini--Lyons--Schramm Conjecture 4.10; it is not a comparison of expected entropy rates.

## 1. Result and quantifiers

For any \(\epsilon>0\) there exist a connected, locally finite Cayley graph \(G\), its closed transitive unimodular left-translation group \(\Gamma\), and bond percolations \(\omega_-\subseteq\omega_+\) whose **joint** law is invariant and ergodic under \(\Gamma\). Every open component of either percolation is infinite, and \(\omega_+\) is connected. For a fixed environment \(\omega\), use the delayed simple walk at the identity \(o\): choose uniformly from the current vertex and all ambient neighbors, and stay put when the proposed edge is closed. Its quenched location entropy rate is
\[
 h(\omega)=\lim_{n\to\infty}\frac{1}{n}\mathsf H_\omega(X_n).
\]
The limits exist for both walks almost surely. There is an event of strictly positive probability, measurable already in \(\omega_-\), on which
\[
 h(\omega_-)>0,\qquad h(\omega_+)<\epsilon\,h(\omega_-).                 \tag{1}
\]
Conditioning on both root clusters being infinite leaves the same positive probability of a violation.

In [BLS, §2 and §4], entropy is the limiting entropy of the location of the rooted walk, and the delayed chain itself is defined given the environment. In 4.10 the two nested percolations are invariant under a common closed transitive unimodular subgroup; there is no requirement that the root clusters be indistinguishable, that the smaller one have a unique infinite component, or that the comparison be averaged. Joint ergodicity of the percolation law does not imply indistinguishability of its open clusters (compare [BLS, Lemma 4.2]). Our counterexample concerns the rooted comparison. It does not reverse the comparison of the *expected* rates, or address the variant imposing connectivity on the smaller percolation.

Here and below \(\mathsf H_\omega\) means conditional on the fixed environment, not on the endpoints of any auxiliary clock. All logarithms are natural.

## 2. The invariant nested pair

Let \(d\ge2\), \(B=(\mathbb Z/d\mathbb Z)\rtimes C_2\) (the last element acts by inversion), and use the \(d\) reflections as generators of \(B\). Each element has one neighbor for each element of the opposite parity class; the right-generator Cayley graph on \(B\) is \(K_{d,d}\). Put \(A_0=A_1=(C_2)^m\), taking two distinct copies, \(F=A_0*A_1\), and take the ambient right-generator Cayley graph of \(B\times F\times\mathbb Z\) with these reflections, the \(m\) coordinate involutions in each factor of \(F\), and the two generators \(\pm1\) of \(\mathbb Z\). Write \(s=d+2m+2\) for its degree and \(D=s+1\). A row means an element of \(B\) with its \(F\times\mathbb Z\) copies. Left translations act transitively; their subgroup is discrete and closed because a translation is determined by its value at the identity. A discrete group is unimodular.

Choose one center \(c_i\) of parity \(i\) in \(K_{d,d}\), and one noncentral vertex \(v_i\) of parity \(i\), for \(i=0,1\). Set the open base edges in the upper graph to be all edges incident to either center, a double star with center bridge \(c_0c_1\). In the lower graph open just the two disjoint edges \(c_0v_1,\ c_1v_0\). In both graphs, in a row of parity \(i\) open precisely the \(m\) horizontal \(F\)-edges in \(A_i\), and open all line edges. Base and line rules are identical at all horizontal coordinates. Thus these are deterministic nested edge sets. Put the uniform probability measure on their **common** left translates by \(b\in B\). Translations by \(F\times\mathbb Z\) fix the two templates, and translations by \(B\) act transitively on the orbit of pairs. The law is jointly invariant and ergodic, even if some translates coincide. In particular the row labels for the horizontal factors are translated with the base edges, not rerandomized separately. They still have opposite factors on each base edge.

Each vertex belongs to an infinite line of open edges in both fields. In the upper field one can traverse the connected base at any fixed \(F,\mathbb Z\) coordinates, use a row of each parity to perform all generators of \(F\), and also move arbitrarily in \(\mathbb Z\); the upper field is connected. The root row lies on one of the two lower edges with probability \(4/|B|=2/d\); denote this event by \(E\). The event is detectable from an open base bond in the smaller field incident to the root. The root belongs to a line times a finite horizontal group when its row is unmatched, but those clusters are infinite too. On \(E\), its lower base coordinate alternates between two rows of opposite types.

## 3. Entropy bounds in physical time

For now use a continuous-time walk with rate one along each open edge. A common bound used below is the following. For a variable \(W\) in a group with a word metric on \(r\) generators (including their inverses), if \(v=\mathbb E|W|\), then
\[
 \mathsf H(W)\le 1+\log(1+v)+v\log r.                                  \tag{2}
\]
Condition on the length; there are at most \(r^k\) words of length \(k\), and among distributions of length of mean \(v>0\) the geometric distribution maximizes the entropy, which is then at most \(1+\log(1+v)\). Zero mean is trivial. If two coupled group-valued positions are \(Y,Y'\), each is determined by the other and their quotient \(Y^{-1}Y'\); the difference of their entropies is bounded by the quotient's entropy.

**Upper field, every root.** Freeze a translate. The base coordinate is itself the rate-one walk on the upper base. If \(C\) is the two translated centers, its center-membership indicator is a continuous-time two-state chain with rates \(1\) into \(C\) and \(d-1\) out. The bridge stays within \(C\). Therefore
\[
 \mathbb E_\omega\int_0^t{\bf1}_{C}(B_u)\,du\le \frac{t+1}{d}.           \tag{3}
\]
This follows by integrating \(d^{-1}+({\bf1}_{C}(B_0)-d^{-1})e^{-du}\); it is not an average over the translates. Mark each horizontal jump in a center and each traversal of the center bridge. The mark intensity is exactly \(m+1\) when the base coordinate is in \(C\), zero elsewhere. With \(N_t\) marks up to \(t\), (3) gives \(\mathbb E_\omega N_t\le (m+1)(t+1)/d\). Between marks the base stays in a single star with its center (the bridge is the only connection between the two stars). There are no horizontal jumps at the center between marks; off-center rows in that star all have the same horizontal factor. Their entire horizontal product is a single group element of length at most \(m\), including the possibility of no jumps. A mark itself uses at most one horizontal letter. Thus the horizontal position \(F_t\) satisfies
\[
 \mathbb E_\omega |F_t|\le m+(m+1)^2(t+1)/d.
\]
The base entropy is at most \(\log(2d)\); the line coordinate, with jump rates one in each direction, has expected absolute displacement at most \(\sqrt{2t}\), and thus entropy \(o(t)\) by (2). Applying (2) in \(F\) and using subadditivity of joint entropy gives
\[
 \limsup_{t\to\infty} t^{-1}\mathsf H_\omega(X_t)
             \le \frac{(m+1)^2\log(2m)}{d}                              \tag{4}
\]
for every upper translate.

**Lower field, on the two edges.** Freeze a lower environment satisfying \(E\). The base flips at rate one. Conditional on its path, one can run independent rate-one coordinate clocks in the current horizontal factor and independent line clocks; the base itself is independent of these Poisson clocks. On successive complete base holding intervals of lengths \(T_1,T_2,\ldots\) the horizontal products \(U_j\) are independent in alternating factors \(A_i\). The \(T_j\) are i.i.d. exponential with mean one. For \(T_j=u\), the \(m\) coordinate bits of \(U_j\) are independent with parameter \(q(u)=(1-e^{-2u})/2\). The identity has maximal probability before and after averaging in \(u\). The entropy of one bit is at least \(q\) for \(q\le1/2\), by comparison with \(-\log(1-q)\). Since \(q(1)>1/4\) and \(e^{-1}>1/3\), one obtains
\[
 \mathsf H_\omega(U_j)\ge m/12,\qquad
 p_0=\mathbb P_\omega(U_j=e)=\int_0^1 ((1+z^2)/2)^m\,dz
          \le 2/(m+1).                                                 \tag{5}
\]
The integral uses \(z=e^{-T_j}\), uniform on \([0,1]\), and the bound follows by replacing \(z^2\) by \(z\).

Put \(Y_j=U_1\cdots U_j\) in the free product. Call interval \(j\) bad when \(Y_{j-1}\) ends in the same factor as \(U_j\) (the factor is assigned even if \(U_j=e\)). Interval 1 is good. Given the prefix through \(j-2\), at most one value of \(U_{j-1}\) can make \(j\) bad: it must either cancel the last syllable if that syllable belongs to the factor of \(U_{j-1}\), or be the identity if the last syllable belongs to the other factor. In the empty-word case no value produces a bad interval. This uses alternation of the two factors. Thus a bad interval has probability at most \(p_0\).

To recover \((U_1,\ldots,U_n)\), supply the final \(Y_n\), a trit for each interval (bad, good with zero, good with nonzero), and the exact list of values in bad intervals. Decode from the end: in a bad interval right-multiply by the inverse of the supplied value; in a good zero interval do nothing; in a good nonzero interval strip the last syllable, which is exactly the corresponding value. The trits cost at most \(n\log3\) in entropy. Conditioned on them, the bad data cost at most \(m\log2\) times their known number. Independence and (5) yield
\[
 \mathsf H_\omega(Y_n)\ge n(m/12-\log3-mp_0\log2)\ge n(m/12-4).          \tag{6}
\]
This is a bound on the endpoint entropy, not merely on the entropy along the path.

For deterministic physical time \(t\), take \(n=\lfloor t\rfloor\) and \(S_n=\sum_{j\le n}T_j\). The conditional number of horizontal jumps in the interval between \(t\) and \(S_n\), given the base path, has mean \(m|t-S_n|\). Its expectation is \(O_m(1+\sqrt t)\) because \(S_n\) has mean and variance \(n\). The \(F\)-quotient between the two positions has length at most this number of jumps. By (2) its entropy is \(o(t)\). At \(S_n\) the horizontal position is \(Y_n\), while projecting the full position at \(t\) onto \(F\) cannot increase entropy. This proves
\[
 \liminf_{t\to\infty} t^{-1}\mathsf H_\omega(X_t)\ge m/12-4
                 \quad\text{for each lower environment on }E.         \tag{7}
\]

## 4. Delayed time and existence of the rates

For fixed \(\omega\), uniformize the continuous-time chain by an independent rate-\(D\) Poisson clock and use its proposals as the steps of the delayed walk. At \(t=n/D\), the continuous-time position is the delayed position at the independent mean-\(n\) Poisson index \(M\). Their quotient has ambient word length at most \(|M-n|\), whose mean is at most \(\sqrt n\). The resulting conditional entropy difference is \(o(n)\) by (2). Consequently (4) and (7) imply
\[
 h(\omega_+)\le \frac{(m+1)^2\log(2m)}{dD},
 \qquad h(\omega_-)\ge \frac{m/12-4}{D}\quad\text{on }E,                \tag{8}
\]
provided the limits exist.

For either marginal, stationarity of the environment viewed from the walker follows from symmetry of the delayed kernel and invariance of that marginal. Explicitly, for a bounded function \(g\) of the rooted field and a root \(o=e\), sum \(\mathbb E[p_1^\omega(o,y)g(y^{-1}\omega)]\) over \(y\). Changing variables \(\omega\mapsto y^{-1}\omega\) changes the transition to \(p_1^\omega(y^{-1},o)\); the sum of these transitions is one by symmetry. The integrated law of walk plus field is stationary under the one-step path shift recentered at the new root. On this law \(-\log p_n^\omega(o,X_n)\) is subadditive under the recentered shift, by the semigroup inequality using the walk's intermediate vertex. It lies in \([0,n\log D]\) along any possible trajectory (the probability of a particular possible path is at least \(D^{-n}\)). The subadditive ergodic theorem and dominated convergence conditionally on \(\omega\) yield the quenched entropy limits, separately for each marginal. Simultaneous existence for the two walks follows by intersecting the two probability-one events; no stationarity of the *pair* viewed from either walk is needed. Finite support then also gives existence at every positive-mass translate.

Take \(m=96\), so \(m/12-4=4\), and then \(d>\max(2,(97)^2\log(192)/(4\epsilon))\). The upper bound in (8) is strictly less than \(\epsilon\) times the lower bound on \(E\), proving (1). For example \(d=32768\) already gives strict reversal at \(\epsilon=1\), since \(\log192<8\) and \(97^2\cdot8<4\cdot32768\).

## 5. Source and overlap

* I. Benjamini, R. Lyons and O. Schramm, [Percolation Perturbations in Potential Theory and Random Walks](https://rdlyons.pages.iu.edu/pdf/perturb.pdf), 1999, §2 for the entropy and translation-group conventions, §4 for the rooted delayed walk, Lemma 4.2 for the additional indistinguishability hypothesis, and [preprint PDF p. 21](https://rdlyons.pages.iu.edu/pdf/perturb.pdf#page=21) for 4.10 and 4.11. Theorem 4.3 explicitly asks for an invariant law of the pair for a different comparison, of expected speed on Coxeter Cayley graphs. [R. Lyons's 2023 ICERM slides](https://app.icerm.brown.edu/assets/484/6047/6047_4133_100120231130_Slides.pdf#page=41) restate the infinite entropy question, separately from the finite factor question.
* R. Lyons and G. White, [Monotonicity for continuous-time random walks](https://rdlyons.pages.iu.edu/pdf/major-pub.pdf#page=3), Ann. Probab. 51 (2023), 1112–1138, explicitly refute the separate finite-graph Conjecture 4.11 (their Conjecture 1.4) and discuss a finite-graph comparison up to a multiplicative constant just after their six-vertex-star example. Their finite-time averaged-versus-rooted distinction is different from the rooted asymptotic violation here. C. Defant and K. Ono, [arXiv:2608.27708](https://arxiv.org/abs/2608.27708), address another question in Lyons–White, concerning even-power \(\ell^p\) distance in dihedral groups. K. Sakamoto, [arXiv:2609.08519](https://arxiv.org/abs/2609.08519), concerns continuity of speed and entropy under hyperbolic Bernoulli percolation, not the nested-pair entropy comparison.
* The finite double star and two-edge partial matching in the present construction have a common invariant ergodic orbit. The obstruction uses the entropy at roots seeing a matched edge, rather than a reversal of the expected rates. Neither separate invariance of two marginals nor the finite-graph counterexample suffices for the joint rooted assertion.
