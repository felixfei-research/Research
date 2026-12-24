# Cover times and strictly positive local times on compact real trees

Felix Dongting Fei · December 17, 2026; clarification December 24, 2026

## Abstract

For Brownian motion on a deterministic compact real tree with a finite full-support speed measure and jointly continuous local times, the cover time is the infimum of times with strictly positive local time at every point. This extends the Brownian continuum random tree identity of Andriopoulos, Croydon, Margarint and Ménard to this deterministic class. A common Gaussian driver leaves at most one exceptional initial value for a graft's squared Bessel field. The attachment value at the shifted finite-skeleton cover time is atomless, so the exception has probability zero.


## Statement
Let \((T,d)\) be a deterministic compact real tree and let \(\mu\) be a finite nonzero Borel measure of full support. Use the canonical Brownian motion \(X\) of the tree resistance form with resistance metric \(2d\), speed measure \(\mu\), and local times \(L_t(y)\) normalized by the occupation formula. Suppose these local times have a jointly continuous version under each starting law \(\mathbb P_x\). Write \(\tau_{\rm cov}=\inf\{t\ge0:X[0,t]=T\}\).
**Theorem.**

For every \(x\in T\), almost surely under \(\mathbb P_x\),
\[
 \tau_{\rm cov}
   =\inf\{t\ge0:\min_{y\in T}L_t(y)>0\}<\infty.
\]

The minimum is justified by compactness and continuity. The assertion for every \(x\) is under each separate starting law, not one simultaneous sample path for all starting points. On a singleton, both infima are zero. In the rest of the proof take \(T\) nontrivial and root it at the chosen start \(o\).

The theorem addresses the real-tree part of Problem 1 in Andriopoulos, Croydon, Margarint and Ménard [1], including their Assumption 1 (a uniform polynomial lower volume bound). The local-time continuity hypothesis here does not require that bound. The theorem does not address the extensions to loop-containing spaces or general resistance spaces asked about in the same problem. The finite-skeleton Ray–Knight decomposition is from [1]; the proof below shows that its remaining deterministic dichotomy (their Assumption 2) always holds under the stated continuity.

## Continuous Gaussian labels
Write \(\mathcal F\) for the energy domain and \(\mathcal E\) for the energy. Let \(H_1\) have norm squared \(\mathcal E(f,f)+\|f\|_{L^2(\mu)}^2\), and \(H_{o,0}=\{f\in\mathcal F:f(o)=0\}\) have norm squared \(\mathcal E(f,f)\). The resistance inequality reads
\[
 |f(y)-f(z)|^2\le 2d(y,z)\mathcal E(f,f).
\]
Integrating over \(z\) shows boundedness, uniformly in \(y\), of point evaluation on \(H_1\); the same inequality gives norm continuity of the evaluation functionals. The inner products of their Riesz representatives give a symmetric jointly continuous one-resolvent density \(u_1(y,z)\). The same construction works at any positive resolvent parameter. Every singleton has positive capacity by the evaluation bound, so there are no exceptional starting points. In particular the canonical recurrent process of the compact regular resistance form has symmetric continuous resolvent densities at all starting points, as required in the Gaussian continuity criterion of Marcus and Rosen [2, 3]. By that criterion, the Gaussian field \(G_1\) with covariance \(u_1\) has a continuous version.

The pinned killed Green Gaussian \(G_o\) has reproducing-kernel space \(H_{o,0}\). Since \(\|f\|_{L^2(\mu)}^2\le 2\operatorname{diam}(T)\mu(T)\mathcal E(f,f)\) for \(f(o)=0\), every finite linear combination \(F\) of evaluations satisfies
\[
 \|F\|_{H_{o,0}^*}^2
 \le \bigl(1+2\operatorname{diam}(T)\mu(T)\bigr)\|F\|_{H_1^*}^2.
\]
In particular this holds for the difference of any two increments. On finite sets of ordered pairs at distance at most \(\delta\), Sudakov–Fernique bounds the expected maximum increment of \(G_o\) by the expected maximum for \(G_1\) times the square root of the displayed constant. Take increasing finite subsets of the ordered pairs of a fixed countable dense set, including reversals and the diagonal. Continuity of \(G_1\) and Fernique integrability imply that its expected supremum modulus tends to zero as \(\delta\downarrow0\). Monotone limits therefore show that \(G_o\) is uniformly continuous on the dense set almost surely. Its extension is the continuous pinned Green Gaussian. The covariance of \(W=G_o/\sqrt2\) is the length of the common part of the two rooted arcs. Restriction to a graft and subtraction of the value at its root gives the same continuous Gaussian label there.

We also need uniform divergence of local time, without polynomial volume growth. With the same energy convention, the second generalized Ray–Knight theorem at inverse root local time \(u\) gives the identity in law
\[
 \left(L_{\tau(u)}+\frac{(G_o')^2}{2}\right)
 \ \stackrel{\rm law}{=}\
 \frac{(G_o+\sqrt{2u})^2}{2},
\]
where \(G_o'\) on the left is independent of the local times and both pinned Gaussians have the same law. The inverse local times are finite by recurrence and regularity of each point. For \(u=n\) a positive integer, Gaussian supremum tails imply that, except for probability \(Ce^{-cn}\), the right-hand field has infimum \(\ge c_1 n\), and the independent square on the left has supremum \(\le c_1 n/2\), after choosing the two deterministic Gaussian thresholds proportional to \(\sqrt n\). Thus \(\inf_y L_{\tau(n)}(y)\ge c_1n/2\) eventually, by Borel–Cantelli. Monotonicity gives uniform divergence. In particular the cover time is finite, since the local-time support lies in the visited set.

## A common driver for grafts
Let \(S\) be a finite subtree. Each component of \(T\setminus S\) has a unique attachment to \(S\); adjoining that point gives a compact rooted graft. The components are at most countably many because they are open and \(T\) is separable. Fix one, with root \(a\), and take its continuous Brownian label \(W\), independent of the skeleton local-time field. For \(b>0\), along each rooted arc solve the scalar integral equation
\[
 R_b(t)=b+W(t)-\int_0^t\frac{ds}{2R_b(s)}
\]
up to the first zero and set \(R_b=0\) thereafter. Define \(R_0=0\). With continuous forcing the equation for \(R_b-W\) is an ordinary integral equation with locally Lipschitz drift while the solution is positive, so it is uniquely defined until zero. A finite endpoint of its positive interval is a zero limit: on a finite arc the increasing drift integral is bounded as long as \(R_b\ge0\). Positive solutions agree on shared initial segments. Along an arc the field \(W\) is Brownian motion, and Itô's formula shows that \(R_b^2\) is \(\mathrm{BESQ}^0\) with starting value \(b^2\). Brownian labels have independent increments on different branches after their common segments; thus on each finite rooted subtree the field has the prescribed branching squared Bessel law.

The construction gives continuous fields on the whole graft. For vertices approaching \(y\), their meeting points with the root-to-\(y\) arc approach \(y\). Along the remaining short arc, the increase of \(R_b\) is at most the Gaussian oscillation (also if it is absorbed). If the value at the meeting point stays bounded away from zero, the possible decrease until the first half-drop is bounded by the oscillation plus a constant times the remaining length. If the meeting value tends to zero, the same bound on increases and nonnegativity suffice. Continuity along the fixed arc then proves the assertion. The identical construction for positive dimensions needed on the finite skeleton uses the usual one-dimensional squared Bessel paths and branching. For whole-tree uses in the hitting-time decomposition of [1], the \(\mathrm{BESQ}^2\) law is the sum of squares of two continuous Brownian labels plus an initial vector of prescribed length.

For each realization of the common driver, there is at most one \(b>0\) for which \(R_b^2\) has a zero somewhere but not on any open ball away from \(a\). In fact for \(b_2>b_1\), before the lower path is absorbed,
\[
 R_{b_2}(t)-R_{b_1}(t)\ge b_2-b_1
\]
by subtraction of the two integral equations. If the upper field is zero at \(y\), the lower one has reached zero at an ancestor strictly before \(y\). A sufficiently small ball about \(y\) lies in the descendant component beyond that ancestor, where the lower field is identically zero. The root of the chosen graft is not such a zero because its initial value is positive. This proves the at-most-one statement. The sets used here are measurable: solutions stopped on levels \(1/n\) can be constructed by the continuous-forcing equations, and continuity lets minima and zero balls be tested on countable dense sets. We do not use any distributional assertion about the exceptional starting value itself.

## Atomlessness at the shifted cover time
Choose the deterministic finite skeletons of [1, §2.2] from a dense set of distinct points \(o=x_0,x_1,\ldots\), with \(x_1\ne o\), and take their fixed admissible rational parameters \(\varepsilon,\delta\), \(0<2\delta<d(o,x_1)\). In the trace clock on \(S=T^{(\varepsilon)}\) the process is Brownian motion with length speed measure. Denote its shifted cover time by \(\sigma\): cover \(S\), then hit the point \(\Delta_\delta\) specified by (25) of [1] at distance \(\delta\) from the last cover position. Denote the corresponding original-clock time by \(\widehat\sigma=\tau_{\rm cov}^{(\varepsilon)}(\delta)\).

Fix any \(a\in S\). On the event that its local time at \(\sigma\) is positive, that value is the label of a nontrivial excursion from \(a\) for the trace process. If the stop is away from \(a\), it is inside such an excursion. If the stop is at \(a\), the last cover position is strictly earlier and not \(a\), and the stop is the first subsequent hit of \(a\). It is the right endpoint of the excursion containing that last cover position. At or before the initial hit of \(a\), local time at \(a\) is zero. This argument includes skeleton endpoints and makes no independence assumption about the selected excursion.

After the initial hit, the excursion process indexed by local time at \(a\) has intensity Lebesgue measure in its label times the excursion measure. For each deterministic \(u>0\), with probability one no nontrivial excursion carries label \(u\), by sigma-finiteness (use a countable union of finite intensity excursion classes). Hence the distribution of stopped local time at \(a\) has no atom on \((0,\infty)\). The normalization of the trace local times is the occupation normalization of [1, Lemmas 2.10--2.11 and Proposition 2.9(a)]; a deterministic change of units would also preserve atomlessness.

## The deterministic dichotomy
We describe precisely why the inputs from [1] apply without their polynomial volume assumption. The local-time continuity arguments of [1, §2.2] require only joint continuity, as their Remark 2.2 observes; the required uniform divergence is proved above. The trace change in Lemmas 2.10--2.11 uses the trace form, local-time occupation and continuity, and full support of skeleton length measure. The first Ray–Knight comparison at a point hitting time in their Lemma 2.12 uses continuous squared Bessel and Gaussian versions and the continuous positive-parameter potential densities in the Marcus--Rosen finite-dimensional formula used in (28). These were supplied in §2--3: the matrix in their (28) is made from the killed Green kernel, not the one-resolvent. On a tree rooted at \(o\) it is \(2d(o,y\wedge z)\), twice the common arc length, independent of the speed measure. Their finite-dimensional identities (27)--(30) therefore pass to continuous versions unchanged. The additivity and branch Markov properties of Lemma 2.13 hold on all finite subtrees by the usual squared Bessel laws, and hence for the continuous fields. With these inputs, the finite induction through first visits to skeleton leaves and the final shifted hit proves Proposition 2.9(b) for the present speed measures as well. Corollary 2.14 then gives strict positivity of the whole finite-skeleton field at \(\widehat\sigma\), using \(\mathrm{BESQ}^2\) on the skeleton.

By Proposition 2.9(b), conditional on the skeleton field at \(\widehat\sigma\), the off-skeleton fields are independent \(\mathrm{BESQ}^0\) graft fields rooted at the corresponding attachment values \(\ell_a\). Thus they may be realized with independent continuous Gaussian drivers, independent of the whole skeleton field, using initial square root \(b=\sqrt{\ell_a}\). For a fixed graft, condition instead on its Gaussian driver, which is independent of the skeleton attachment data in this representation; no conditioning on a selected excursion as if it were independent is used. There is at most one exceptional \(b\) by §3. Its probability of matching the attachment square root is zero, by the strict positivity and positive-label atomlessness just proved. Different attachment values need not be independent. The countable union over grafts still has probability zero. It follows that the complete field is either positive everywhere or vanishes on a relatively open ball; a ball strictly inside a graft can be chosen small enough to be a ball in \(T\).

Taking the countable union of null sets over admissible rational skeleton parameters verifies Assumption 2 of [1]. Their Proposition 2.7 now gives the asserted identity for the start \(o\). Rooting at each fixed \(x\) proves the statement under every starting law.

## References

1. G. Andriopoulos, D. A. Croydon, V. Margarint and L. Ménard. [On the cover time of Brownian motion on the Brownian continuum random tree](https://arxiv.org/abs/2410.03922v2). arXiv:2410.03922v2.
2. M. B. Marcus and J. Rosen. [Sample path properties of the local times of strongly symmetric Markov processes via Gaussian processes](https://doi.org/10.1214/aop/1176989524). Ann. Probab. 20 (1992), 1603--1684.
3. M. B. Marcus and J. Rosen. *Markov Processes, Gaussian Processes, and Local Times*. Cambridge University Press, 2006.
