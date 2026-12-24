# Sharp angular integrability for the derivative martingale of branching Brownian motion

**Felix Dongting Fei**  
December 17, 2026; clarification December 24, 2026

**Abstract.** For binary rate-one branching Brownian motion with generator \(\Delta\), the limiting angular derivative-martingale density belongs almost surely to every finite \(L^p\) in dimension two and to \(L^p\) for \(1\le p<(d-1)/(d-2)\) in higher dimensions. Together with the local divergence of Graham, Mytnik and Ryzhik, this gives the sharp power threshold. In dimension \(d\ge3\) an integral criterion determines integrability at this threshold for each fixed logarithmic correction satisfying the smooth positive-index regular-variation assumptions of Theorem 2. In the divergent case the corrected integral is infinite in every nonempty open set.

## Model and statements

Start binary branching Brownian motion from a single particle at the origin of \(\mathbb R^d\); the branching rate is one and the Brownian generator is \(\Delta\). Write \(\mathcal N_t\) for the particles alive at time \(t\). For each \(\theta\in S^{d-1}\) set
\[
 u_v(t,\theta)=\theta\cdot X_v(t)-2t,\qquad
 W_t(\theta)=\sum_{v\in\mathcal N_t}e^{u_v(t,\theta)},\qquad
 Z_t(\theta)=\sum_{v\in\mathcal N_t}(-u_v(t,\theta))e^{u_v(t,\theta)} .
\]
Use the jointly measurable version of the limit \(Z_\infty(\theta)\) obtained from the integer-time limit where it exists and set it to zero on exceptional values. For each fixed \(\theta\), the standard projected martingale limits hold almost surely, and \(Z_\infty(\theta)>0\) almost surely. Angular integration below is with respect to surface measure.

**Theorem 1 (Power threshold).** Almost surely \(Z_\infty\) belongs to \(L^p(S^{d-1})\) for every finite \(p\ge1\) in dimension two. In dimensions \(d\ge3\) it belongs to \(L^p(S^{d-1})\) for every \(1\le p<(d-1)/(d-2)\). Graham, Mytnik and Ryzhik [1, Thm. 1.1] prove local divergence at and above the latter threshold, and local unboundedness in dimension two.

**Theorem 2 (Critical integral test).** Let \(d\ge3\), \(a=(d-2)/2\), and \(p_*=1+1/(2a)\). Fix a positive function \(L:[1,\infty)\to(0,\infty)\), extended continuously and positively over the compact initial interval, eventually nondecreasing and \(C^2\), regularly varying at infinity of index \(b>0\), and satisfying \(|L^{(j)}(y)|/L(y)\le C y^{-j}\) for \(j=1,2\) at large \(y\). Put \(\Phi(x)=x^{p_*}/L(\log(e+x))\). If
\[
 \int^\infty \frac{dy}{L(y)^{1/p_*}}<\infty ,
\]
then \(\int_{S^{d-1}}\Phi(Z_\infty)\,d\theta<\infty\) almost surely. If the test diverges, almost surely \(\int_U\Phi(Z_\infty)\,d\theta=\infty\) for every nonempty open \(U\subset S^{d-1}\). The almost-sure assertion is for each fixed \(L\). For \(L(y)=y^q\) the threshold is \(q>p_*\), with divergence also at equality. Nonpositive \(q\) follows directly from the known critical power divergence.

We use the curved-barrier martingale framework and angular \(L^1\) result of Stasiński, Berestycki and Mallein [2]. The power integrability below the critical index is the sharpness question posed after Graham–Mytnik–Ryzhik [1, Thm. 1.1]; their power divergence and radial crossing criterion are prior results. The moment estimates below and the radial crossing criterion of [1, Thm. 1.3] allow removal of the barrier at the sharp power scale and at its critical logarithmic refinements.

## Spine normalization and the harmonic weight

Fix \(\theta\) and suppress it in the notation. From shifted location \(u\) at time \(t\), many-to-one gives the weighted expectation of an ancestral functional through time \(s\) as \(e^u\) times its expectation for driftless Brownian motion \(U\) of variance rate two started at \(u\). Indeed the branching expectation is \(e^{s-t}\); exponential tilting the variance-two Brownian increments cancels the deterministic drift \(-2(s-t)\) and the remaining exponential factor. The integer-time skeleton meets the boundary-case assumptions of Aïdékon and Shi [3, Thm. 1.1]. The many-to-one identity gives the centered spine and its second moment; conditioning on the finite unit-time genealogy gives the required weighted logarithmic moments by Gaussian exponential moments and finite Yule count moments. Thus \(\sqrt n\,W_n\) is tight. We also use the standard fixed-direction limits in [1, Eq. (1.3)].

Take \(g(t)=A+B\log(1+t)\) with \(A,B>0\). Kill ancestral paths when the shifted motion first reaches \(g\). For \(u<g(t)\) put \(y=g(t)-u\) and set
\[
 H(t,y)=\lim_{v\to\infty}
 \mathbb E_{t,u}\big[(g(t+v)-U_{t+v})\,\mathbf 1_{\{\text{survive to }t+v\}}\big].
\]
At a bounded time horizon optional stopping of the square-integrable Brownian motion yields the quantity \(y+\int_0^v g'(t+r)\mathbb P_{t,u}(\text{survive to }t+r)\,dr\), since the gap vanishes at the first hit. This increases with \(v\). Freezing the boundary at \(g(t+r)\) and applying reflection bounds survival by \(\min(1,C[y+B\log(1+r/(1+t))]/\sqrt r)\). After the substitution \(r=(1+t)w\), the integrable kernels at zero and infinity give
\[
 0\le H(t,y)-y\le C_B(1+y)(1+t)^{-1/2}.
\]
Markov's property and monotone convergence in the finite-horizon formulas give exact harmonicity under killing. Therefore
\[
 M^g_t(\theta)=
 \sum_{\substack{v\in\mathcal N_t\\ \text{ancestry survives}}}
 e^{u_v(t,\theta)}H(t,g(t)-u_v(t,\theta))
\]
is a positive martingale by many-to-one.

## Weighted endpoints and moments

Let \(s=t+v\), \(z=g(s)-U_s>0\), and \(v\ge1\). Enlarge survival to killing at the constant wall \(g(s)\) throughout the interval. The reflected Gaussian kernel is bounded by \(C(y+g(s)-g(t))z v^{-3/2}\), using \(1-e^{-x}\le x\). Thus, for \(q,b>0\), \(\ell\ge0\), and \(qB<1/2\),
\[
 \sup_{v\ge0}J(t,u,v)+\int_0^\infty J(t,u,v)\,dv
 \le C e^{qg(t)}(1+y),\qquad
 J(t,u,v)=e^{qg(t+v)}\mathbb E_{t,u}[e^{-bz}(1+z)^\ell;\text{survival}].
\]
For \(v\le1\) drop survival and bound the \(z\)-factor by its supremum. For \(v\ge1\) integrate \(z e^{-bz}(1+z)^\ell\) first; the remaining time factor is at most \(C e^{qg(t)}(1+v)^{qB}(y+B\log(1+v))v^{-3/2}\). This gives both bounds uniformly in the delayed start.

From a single particle at \((t,u)\), let \(M_{t,T}\) be the sum of the terminal weights of the surviving descendants at time \(T\). Telescope the \(p\)-th power of subtree masses on the finite binary tree up to \(T\). The result is the sum of the individual leaf weights to power \(p\) and of the branch increments \((x+y)^p-x^p-y^p\), where \(x,y\) are the masses from the two daughters, zero for extinct subtrees. For \(1<p\le2\), this increment is nonnegative and at most \(C_p(x^{p-1}y+xy^{p-1})\). Conditional on time and location of the split the daughter trees are independent, and the conditional first moment, Jensen's inequality for \(p-1\le1\) and the harmonic estimate bound the increment's conditional expectation by \(C e^{pU_s}(1+z)^p\). The unit branch rate turns the expected sum over split times into a time integral. After many-to-one with one \(e^{U_s}\) factor, the time integral and the terminal term are bounded respectively by the integral and supremum of \(J\) with \(q=b=p-1,\ell=p\), multiplied by \(C e^u\). Therefore
\[
 \mathbb E M_{t,T}^p\le C e^{u+(p-1)g(t)}(1+y),\qquad (p-1)B<1/2 .
\]
Tonelli applies to the nonnegative terms.

For \(d=2\) arbitrary moments require a separate integer induction. Fix \(m\ge2\) and choose \(B>0\) so that \((m-1)B<1/2\). Induct on \(1\le j\le m\) in the bound \(C_j e^{u+(j-1)g(t)}(1+y)\) for \(\mathbb E M_{t,T}^j\). The first moment is harmonic. For \(j\ge2\), the two daughter bounds and independence bound each binomial cross term at time \(s\) by \(C e^{2U_s+(j-2)g(s)}(1+z)^2\); after tilting by \(e^{U_s}\) it leaves \(e^{(j-1)g(s)}e^{-z}(1+z)^2\). This is controlled by the time integral with \(q=j-1,b=1,\ell=2\). The leaf term uses the supremum with \(q=b=j-1,\ell=j\), which closes the induction.

## Removal of the barrier

For \(d\ge3\) set \(a=(d-2)/2\) and choose \(B\) with \(a<B<1/[2(p-1)]\) whenever \(1<p<p_*=(d-1)/(d-2)\). In \(d=2\) the integer bound allows \(B>0=a\) for each chosen \(m\). The radial crossing theorem [1, Thm. 1.3] with \(\beta(t)=2\log\log t\) at large \(t\) gives an eventual radial upper bound \(2t+a\log t+2\log\log t\), since \(t\beta'(t)\to0\) and \(\int^\infty dt/[t e^{\beta(t)}]<\infty\). Together with the finite genealogy and continuity on every bounded time interval, this implies that the events \(E_A\) of the radial maximum staying at most \(2t+g(t)-1\) for all \(t\) increase to full probability over integer \(A\). On \(E_A\) there is no killing in any direction. At integer times the comparison is
\[
 0\le M^g_n-Z_n\le g(n)W_n+
 C(1+n)^{-1/2}\big[(1+g(n))W_n+Z_n\big],
\]
where the bracket is the nonnegative sum of weights \(e^{u_v}(1+g(n)-u_v)\). For each direction the right hand side tends to zero in probability on \(E_A\), by tightness of \(\sqrt nW_n\) and convergence of \(Z_n\). The positive martingale limit must therefore coincide with \(Z_\infty\) there. Joint measurability follows from the finite genealogy construction, measurable \(H\), and the measurable limit definitions. Fubini gives equality for almost all directions almost surely on each \(E_A\); Fatou and the uniform-in-direction moment estimates give \(\mathbb E\int |M_\infty^g|^p\,d\theta<\infty\). Countable \(A\) and countable exponents approaching the threshold give Theorem 1, using monotonicity on a finite sphere and the known \(L^1\) case. These estimates do not assume independence of projections in distinct directions.

## The convergent critical test

For large \(t\) put \(\beta(t)=p_*^{-1}\log L(\log t)\). The derivative bound implies \(\beta'(t)=O(1/(t\log t))\). Substitution \(y=\log t\) converts the radial crossing integral of [1, Thm. 1.3] into exactly the test of Theorem 2. Use
\[
 g(t)=A+a\log(1+t)+p_*^{-1}\log L(\log(e+t))
\]
at large \(t\), with a fixed smooth positive nondecreasing initial extension up to the additive constant \(A\). The derivative is between zero and \(C/(1+t)\). The previous harmonic estimates used only this increment bound, and hence still hold. The no-crossing event \(E_A\) again increases to full probability in the convergent case by [1]; the same comparison identifies \(Z_\infty=M^g_\infty\) almost everywhere on those events, because \(g(t)=O(\log(1+t))\).

For the tilted process started at zero we need a better endpoint bound. For large \(s\), survival to \(s/3\) is at most \(C_A/\sqrt{s}\): condition at \(s/6\), freeze the wall at \(g(s/3)\), and apply reflection for the remaining \(s/6\). The expected killed gap at \(s/6\) is bounded by \(H(0,g(0))\) and the wall increment between \(s/6\) and \(s/3\) is uniformly bounded. Compose this first-third kernel with the unrestricted middle-third heat kernel, bounded by \(C/\sqrt{s}\). In the last third enlarge to killing at the fixed wall \(g(s)\). The integral of that kernel over all starts equals survival from \(g(s)-z\) by symmetry and is at most \(Cz/\sqrt{s}\). Thus the killed endpoint density at \(g(s)-z\) is bounded by \(C_A z s^{-3/2}\).

Choose a fixed small \(\delta_0>0\) so that \(p_*-\delta\) for \(0<\delta\le\delta_0\) stays in a compact subinterval of \((1,2]\). The tree-increment bound is uniform in these powers by homogeneity and the elementary power difference bound on this compact interval. So are the bounded \(z\)-factors for short times and the integrals of \(z e^{-(p_*-\delta-1)z}(1+z)^{p_*-\delta}\) for large times. The improved endpoint density in the fractional moment argument then gives
\[
 \mathbb E[(M_\infty^g)^{p_*-\delta}]
 \le C\left(1+\int_1^\infty s^{-3/2}e^{(p_*-1-\delta)g(s)}\,ds\right).
\]
The terminal term is uniformly bounded in \(T\) and \(\delta\), since \(s^{-3/2}e^{(p_*-1)g(s)}\) is bounded by \(C s^{-1}L(\log(e+s))^{(p_*-1)/p_*}\), a bounded function of large \(s\) by regular variation. Fatou passes to the limit.

For \(z\ge0\) set
\[
 K(z)=\int_0^{\delta_0}\frac{e^{-\delta z}}{\delta L(1/\delta)}\,d\delta .
\]
It is bounded, and \(K(z)\asymp 1/L(z)\) as \(z\to\infty\). Indeed substitute \(v=\delta z\) and multiply by \(L(z)\); the resulting ratio \(L(z)/L(z/v)\) tends to \(v^b\). Potter bounds dominate the integrand by \(C e^{-v}\max(v^{b/2},v^{3b/2})/v\), after choosing \(\delta_0\) small enough. A lower bound comes from \(1\le v\le2\). Consequently for large \(x\), \(\Phi(x)\) is comparable to \(\int_0^{\delta_0}x^{p_*-\delta}\,d\delta/[\delta L(1/\delta)]\); bounded \(x\) cause no problem on finite angular measure. Tonelli and the uniform fractional estimate bound the expected angular integral of \(\Phi(M_\infty^g)\) by a constant plus
\[
 C\int_1^\infty s^{-3/2}e^{(p_*-1)g(s)} K(g(s))\,ds
 \ \le\ C'\left(1+\int^\infty\frac{ds}{s\,L(\log s)^{1/p_*}}\right),
\]
using \(g(s)\sim a\log s\), regular variation, and \(a(p_*-1)=1/2\). This is finite by the test. The equality on the countable increasing family \(E_A\) gives the desired almost-sure conclusion for \(Z_\infty\).

## The divergent critical test

Fix a nonempty deterministic open \(U\subset S^{d-1}\) and a nonempty open \(U'\) with \(\overline U'\subset U\). For deterministic \(T\) and integer \(K\), the divergent radial crossing theorem [1] with \(\beta(t)+K\) gives an almost-sure finite first time \(\tau\ge T\) when a particle in directions in \(\overline U'\) reaches radius at least \(2\tau+a\log\tau+\beta(\tau)+K\). We use a closed condition away from zero radius, and the finite genealogies on bounded time intervals and continuous particle paths give a stopping time; fix a measurable tie-breaking label \(v\). The future subtrees are independent conditionally on \(\mathcal F_\tau\) by the strong branching Markov property.

For each direction the exact derivative decomposition over current labels \(i\) is the sum of
\[
 e^{u_i(\tau,\theta)}
    [Z_s^i(\theta)-u_i(\tau,\theta)W_s^i(\theta)]
\]
at time \(\tau+s\). Use the continuous-time fixed-direction limits, including \(W_s^i\to0\), then conditional Fubini over \(\theta\) and nonnegativity of the limiting \(Z_\infty^i\). This yields \(Z_\infty(\theta)\ge e^{u_v(\tau,\theta)}Z_\infty^v(\theta)\) almost everywhere. On the angular cap \(\Gamma\) of radius \(\tau^{-1/2}\) centered at the direction of \(v\), the multiplier is at least \(c e^K\tau^a e^{\beta(\tau)}\) for all sufficiently large \(T\) (for fixed \(K\)): use \(\cos(\tau^{-1/2})\ge1-1/(2\tau)\) and the radial threshold \(2\tau+O(\log\tau)\). The cap lies in \(U\).

The independent subtree has an almost surely integrable angular density by [2]. Lebesgue differentiation and Fubini give convergence of its normalized cap average at almost every deterministic center to a positive value. Rotational invariance makes the failure probability the same for every deterministic center in the canonical measurable version, so the assertion holds at each deterministic center. Thus for given \(\varepsilon>0\) there are \(c_\varepsilon>0\) and \(T_\varepsilon\) such that the probability of average at least \(c_\varepsilon\), at any deterministic radius at most \(T_\varepsilon^{-1/2}\), is at least \(1-\varepsilon\): use almost-sure convergence at one center, then rotation. Conditional on \(\mathcal F_\tau\) the cap radius and center are fixed for the independent subtree. For \(T\ge T_\varepsilon\), with probability at least \(1-\varepsilon\) the average of \(Z_\infty\) on \(\Gamma\) is at least \(c c_\varepsilon e^K\tau^a L(\log\tau)^{1/p_*}\).

The derivative hypotheses on \(L\) imply that \(\Phi\) is eventually increasing and convex, with
\[
 \Phi''(x)\sim \frac{p_*(p_*-1)x^{p_*-2}}{L(\log x)} .
\]
Use a convex increasing nonnegative minorant equal to \(\Phi\) minus a constant at large \(x\), setting it to zero below a sufficiently large join. Jensen on the cap and its measure comparable to \(\tau^{-(d-1)/2}=\tau^{-ap_*}\) give \(\int_U\Phi(Z_\infty)\,d\theta\ge c'c_\varepsilon^{p_*}e^{p_*K}\) on the same event for \(T\) sufficiently large. Indeed, the logarithm of the lower bound on the average is asymptotic to \(a\log\tau\) for fixed \(\varepsilon,K\), so the ratio of the denominator evaluated there to \(L(\log\tau)\) tends to \(a^b\). For each required integral level choose \(\varepsilon\), then \(K\), then \(T\); the probability of exceeding that level is at least \(1-\varepsilon\) for every \(\varepsilon>0\). A countable sequence of levels and a countable base of open sets give Theorem 2. No independence across crossing times is needed.

## References

1. C. Graham, L. Mytnik and L. Ryzhik. [Persistent anisotropy in multi-dimensional branching Brownian motion](https://arxiv.org/abs/2608.20537). arXiv:2608.20537, 2026. Theorem 1.1 and the subsequent question on angular integrability; Theorem 1.3 for the radial test.
2. R. Stasiński, J. Berestycki and B. Mallein. [Derivative martingale of the branching Brownian motion in dimension \(d\ge1\)](https://arxiv.org/abs/2004.00162). The curved-barrier framework and angular \(L^1\) theory.
3. E. Aïdékon and Z. Shi. [The Seneta–Heyde scaling for the branching random walk](https://arxiv.org/abs/1102.0217). Theorem 1.1.
