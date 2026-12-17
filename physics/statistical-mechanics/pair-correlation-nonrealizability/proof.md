# An Open Set of Strictly Positive Pair Correlations with No Pair Gibbs Realization

Felix Dongting Fei · December 17, 2026

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

## 1. Statement

Use Fourier phase $e^{-ik\cdot x}$ and write $\widetilde p(x)=p(-x)$. Fix **any** dimension $d\ge1$ and intensity $\rho>0$. For a stationary simple point process the ordered pair measure is $\rho^2g(y-x)\,dx\,dy$; write $h=g-1$ and $S=1+\rho\widehat h$. The question is the infinite-volume, positive-temperature reading of Zhang and Torquato [ZT, §VII], not finite-resolution numerical fitting.

By an ordinary pair equilibrium **in this note** we mean the following necessary canonical DLR condition. In each ball $\Lambda$, given the exterior $\eta$ and the actual inside count $n$, the randomly ordered inside positions have density proportional to $e^{-\beta H}$ relative to independent uniform positions $U_n$ in the ball, with a finite positive normalizer, where
$$
H(y;\eta)=\sum_{i<j}v(y_i-y_j)+\sum_i\sum_{z\in\eta}v(y_i-z),\qquad 0<\beta<\infty.
$$
Here $v$ is measurable, even, with values in $\mathbb R\cup\{+\infty\}$, and $\int_{|x|>a}|v(x)|\,dx<\infty$ for some $a$. The tail is summed absolutely (a.s. for Lebesgue-a.e. position by the first moment formula); $+\infty$ excludes the tuple. Constants at fixed count are immaterial. No common bound on range, size, stability constant, temperature, derivatives or activity is imposed. In fact stability is not assumed. This includes the corresponding grand-canonical laws after conditioning on the count. We do not include arbitrary external fields, extra constraints, nonintegrable tails or ground states here.

**Theorem 1 (autocorrelation obstruction).** Suppose
$$
h=I\,p*\widetilde p,\qquad I>0,\quad p\ge0,\quad \int p=1 .
$$
Assume $h\in L^{1+\delta}_{\rm loc}$ for some $\delta>0$ and $h$ is bounded outside some ball. Then these pair data are realizable by a mixing process at the prescribed $\rho$, but by **no** ordinary pair equilibrium as above. This holds for every $\rho$, not only at a maximal density.

**Theorem 2 (open set).** Let
$$
P_a(x)=c_d a(a^2+|x|^2)^{-(d+1)/2},\qquad c_d=\Gamma((d+1)/2)/\pi^{(d+1)/2},\quad a>0 .
$$
In the weighted Fourier–Stieltjes topology of §4, the **whole open ball of radius $A$ about $h_0=A P_2$**, for any $A>0$, consists of realizable data excluded by Theorem 1. Every member has real analytic $g(x)>1$ at all finite displacements, including its continuous extension at zero, and $S(k)>1$ at every finite $k$. The realizing process can have smooth factorial densities of all orders. The center and all radial members admit isotropic mixing realizations. The ambient ball also allows anisotropic perturbations. This is a strong spectral topology, not a claim of exclusion in uniform, $L^2$, or finite-band error.

A separate application in §5 excludes exact realizations in this class of the two positive-$\kappa$ examples in [ZT, §VI.2, (90)–(91)]. Those examples themselves have singular contact values; the open ball does not.

## 2. Two consequences of the fixed-count law

For this section let $g=1+h\ge1$ with $h\in L^1$, locally in $L^{1+\delta}$ and bounded off a ball. Suppose a pair equilibrium exists. We prove
$$
\int v(x)(f*\widetilde f)(x)\,dx\ge0
\quad\text{for every bounded compactly supported probability density }f, \tag{1}
$$
and, unless the process is Poisson,
$$
\int v(x)h(x)\,dx<0 . \tag{2}
$$
First we justify all energy integrals. This prevents a nonintegrable core from evading the comparison.

### 2.1. Local integrability is forced

All actual pairs have finite $v$ a.s., by exhausting space with balls and using the conditional law. Since $g\ge1$, $v$ is finite a.e. For any compact displacement ball $K$, take $\Lambda$ so large that $\inf_{z\in K}|\Lambda\cap(\Lambda-z)|>0$ and some $n\ge2$ occurs with positive probability. Fix a typical such conditioning and then typical Lebesgue positions of particles $3,\dots,n$. Fubini and the finite normalizer give
$$
\int_{\Lambda^2} e^{-\beta(v(x-y)+B(x)+B(y))}\,dx\,dy<\infty
$$
with $B$ finite a.e.; terms not involving $x,y$ are finite a.e. For $E=\{x\in\Lambda:B(x)\le M\}$ the two one-site factors on $E^2$ are bounded below by $e^{-2\beta M}$ in product. For $M$ large, $\inf_{z\in K}|E\cap(E-z)|>0$. Thus $e^{-\beta v}$ is locally integrable. By Hölder, $v^-g$ is integrable locally, hence globally by the tail assumptions.

Write $V=|\Lambda|$ for balls growing to infinity, $N=N_\Lambda$. From the pair formula
$$
\operatorname{Var}N\le(\rho+\rho^2\|h\|_1)V,\qquad N/V\longrightarrow\rho\text{ in }L^2 .
$$
Enlarge $a$ if needed. On a conditioning event $G$ of probability tending to one, $N\le2\rho V$ and the exterior $a$-shell contains at most $V$ particles. The latter follows by the first moment bound. Choose $M>0$ fixed so that $D=\{|z|\le a:v(z)>M\}$ has measure less than $1/[2(2\rho+1)]$. On $G$, sample positions in order uniformly avoiding translates of $D$ about previous and relevant exterior points. At least half the volume is always available. This competitor $Q$ has relative entropy $D_{\rm KL}(Q\|U_n)\le n\log2$, and each one- or two-position marginal density is bounded by $2/V$ or $4/V^2$, respectively, by successive conditioning.

For each conditioning with law $P$, the Gibbs identity gives
$$
D_{\rm KL}(P\|U_n)+\beta E_P H
\le D_{\rm KL}(Q\|U_n)+\beta E_Q H. \tag{3}
$$
Indeed the left side is minus the log normalizer. The actual negative part is integrable in mean by $v^-g\in L^1$ and the pair formula; conditionally the positive part is integrable since $t^+e^{-\beta t}$ is bounded. The competitor uses only the truncated positive core and the integrable tail. In mean over $G$ its positive pair costs are $O(V)$: for inside pairs use $4/V^2$ and integrate the truncated kernel over $\Lambda^2$; for exterior pairs use $2n/V\le4\rho$ and the exterior first moment. Negative costs are integrable by the same bounds. By (3), the mean actual sum of **positive** inside pair costs on $G$ is $O(V)$, with a constant independent of $V$.

For a fixed bounded truncation $b=(v^+\wedge L){\bf1}_{|z|\le a}$, the inside cost on $G^c$ is $o(V)$ in mean. Tile by unit cubes: each intersecting cube contributes at most a constant times the squared count in a fixed enlargement, identically distributed and integrable by stationarity and the pair formula. The expectation of each such bound times $\mathbf1_{G^c}$ is uniformly $o(1)$ by uniform integrability. There are $O(V)$ cubes. Consequently the full mean cost of $b$ divided by $V$, whose limit is $\rho^2\int bg/2$ by the overlap formula, is bounded independently of $L$. Monotone convergence proves $v^+g\in L^1$; in particular $v\in L^1$.

### 2.2. Collapse and uniform competitors

We can now apply (3) without restriction on the conditioning. The full expected actual energy is $O(V)$ in absolute mean. For (1) use the competitor of $n$ independent draws of $f$ inside the growing ball. Its mean relative entropy is $O(V\log V)$ and its mean inside energy is
$$
\tfrac12 E[N(N-1)]\int v(f*\widetilde f).
$$
Its expected absolute exterior cost is at most $\rho^2(V+\|h\|_1)\|v\|_1$, because
$$
E[N\,\eta(dz)]={\bf1}_{\Lambda^c}(z)\rho^2\Big(V+\int_\Lambda h(z-x)\,dx\Big)\,dz .
$$
Divide (3) by $V^2$ and let $V$ grow. This proves (1): a negative quadratic term would favor collapse. For stable potentials the sign in (1) also follows immediately by testing stability on independent points; the conditional argument does not assume stability.

For (2) take $Q=U_n$. The mean actual inside energy divided by $V$ tends to $\rho^2\int vg/2$, and that of the competitor tends to $\rho^2\int v/2$, by the overlap formula and $E[N(N-1)]/V^2\to\rho^2$. Both absolute exterior costs are $o(V)$ in mean: use $|v|g$ for the actual one and the preceding exterior identity with uniform density for the competitor. For every integrable kernel $b$, $\int_\Lambda\int_{\Lambda^c}|b(x-z)|\,dz\,dx=o(V)$ by dominated convergence of the relative overlap loss. Hence
$$
\limsup_{V\to\infty} V^{-1} E D_{\rm KL}(P\|U_N)
\le -\tfrac12\beta\rho^2\int vh . \tag{4}
$$
The left side is strictly positive for any non-Poisson process. Indeed, by convexity and the chain rule,
$$
E D_{\rm KL}(P\|U_N)\ \ge\
D_{\rm KL}(\mathcal L(X_\Lambda)\|\mathrm{Pois}_\Lambda)
-D_{\rm KL}(\mathcal L(N)\|\mathrm{Pois}(\rho V)),
$$
where $\mathrm{Pois}_\Lambda$ has intensity $\rho$. Uniform random ordering does not change these entropies. The subtracted term is at most $O(\log(2+V))+\operatorname{Var}(N)/(\rho V)$ by Stirling's bound, Jensen, and $t\log t-t+1\le(t-1)^2$. For a non-Poisson law some fixed cube has positive relative entropy. Pack a positive density of its translates in $\Lambda$: relative entropy against product Poisson dominates the sum of the marginal relative entropies, by data processing and the chain rule. This proves (2).

## 3. Proof of Theorem 1 and the entropy mechanism

Here $\int h=I>0$, so any realization is non-Poisson. Applying (1) to normalized bounded compact truncations of $p$ and passing to the limit gives $\int vh\ge0$, contradicting (2). Indeed the unnormalized autocorrelations increase to $h/I$ and $|v|h\in L^1$.

For realizability take Poisson parents of intensity $1/I$ with independent Poisson offspring of mean $\rho I$ per parent and independent offsets of density $p$. Forget all labels. Local finiteness and simplicity follow from finite intensity and diffuse positions. Distinct-parent pairs give $\rho^2$, same-parent pairs $\rho^2 I(p*\widetilde p)$. The process is a translation-equivariant factor of independently marked homogeneous Poisson parents, hence mixing (approximate events by events on bounded parent windows). For any radial $p$ it is isotropic. Smooth bounded $p$ with all derivatives bounded and integrable gives smooth factorial densities at every order by the finite sum over partitions according to parents, integrating products of shifted densities per block.

There is a useful independent explanation when $p$ is bounded. Keep the exact same $\rho,h$, but use offspring mean $m>\rho I$, parent intensity $\lambda=\rho^2 I/m^2$, and independent Poisson background of intensity $b=\rho-\lambda m$. Conditional on parents this is Poisson with random intensity $L(x)=b+m\sum_z p(x-z)$. Its relative entropy in any box against intensity-$\rho$ Poisson, divided by volume, is at most $E[L(0)\log(L(0)/\rho)]$ by convexity. The $b$ term is nonpositive by Jensen, and the parent terms by Poisson insertion and Jensen give the upper bound
$$
\lambda m\int p(x)\log(1+m p(x)/\rho)\,dx=O((\log m)/m).
$$
Thus at the exact pair constraints the Poisson relative entropy per volume has infimum zero, not attained: any non-Poisson law has a strictly positive lower rate by the cube argument. This is loss of compactness through rare large clusters, not a forbidden distance or a failure of realizability.

## 4. A quantitative Banach ball

Here is a norm on the data, without reference to realizations or potentials. For a function $q$ on wave vectors set
$$
\|q\|_{\mathcal W}=\inf_{\mu}\int_{\mathbb R\times\mathbb R^d}
(1+|s|)^{(d+3)/2}(1+|y|)^{d+1}\,d|\mu|(s,y),
\quad
q(k)=\int e^{is|k|-ik\cdot y}\,d\mu(s,y),
$$
over finite complex measures representing $q$. This is restriction of a weighted Fourier–Stieltjes algebra in $(t,k)$ to $t=|k|$. The weight is submultiplicative; the null space of the restriction is a closed ideal since the norm dominates the sup norm. Thus the quotient is a unital Banach algebra with $\|1\|_{\mathcal W}=1$. Take its real even part on wave vectors and define
$$
\|h\|_X=\|e^{2|k|}\widehat h(k)\|_{\mathcal W}.
$$
Equivalently define $X$ by inverse transformation of $e^{-2|k|}q(k)$ for such $q$. This deweights the fixed exponential spectral envelope before controlling oscillations. The resulting space contains arbitrary smooth compactly supported spectral changes, Gaussians and $P_a$ for $a\ge2$. For the first two, extend the deweighted function using a smooth cutoff in $t$ on the relevant compact range, or for a Gaussian $e^{-c|k|^2}$ use $e^{2t-ct^2}$ on the line. Smooth compactly supported or Schwartz extensions have all required Fourier moments. For $a>2$ extend $e^{-(a-2)t}$ smoothly to a Schwartz function on the line agreeing for $t\ge0$.

We use the Poisson kernel identity $\widehat P_a=e^{-a|k|}$, continued to $\Re a>0$ (branch continuous from the positive axis). For $r\ge0$,
$$
\frac{1+r^2}{|(1-is)^2+r^2|}\le\sqrt{1+s^2/4}.
$$
Indeed the squared reciprocal is $1-2s^2/(1+r^2)+(s^4+4s^2)/(1+r^2)^2\ge4/(4+s^2)$. Also $\sqrt{1+|x|^2}\le(1+|y|)\sqrt{1+|x-y|^2}$. Hence
$$
|P_{1-is}(x-y)|\le P_1(x)(1+|s|)^{(d+3)/2}(1+|y|)^{d+1}.
$$
Integrating and taking the infimum gives the crucial estimate
$$
|\mathcal F^{-1}(e^{-|k|}q)(x)|\le\|q\|_{\mathcal W} P_1(x). \tag{5}
$$
Fubini is justified by the same bound. In particular $X\subset L^1$ by convolution with $P_1$, and its functions are real analytic by exponential Fourier decay.

Let $\|h-A P_2\|_X=A\varepsilon<A$. Put $q=e^{2|k|}\widehat h/A-1$, so $\|q\|_{\mathcal W}=\varepsilon<1$. By the binomial series in this algebra,
$$
\|\sqrt{1+q}-1\|_{\mathcal W}\le1-\sqrt{1-\varepsilon}.
$$
For $f=\mathcal F^{-1}(e^{-|k|}\sqrt{1+q})$, (5) gives $f\ge\sqrt{1-\varepsilon}\,P_1$ and $f\le2P_1$. Moreover $f$ is real and even, and its derivatives of all orders are bounded and integrable: boundedness follows by Fourier inversion; for integrability, the $L^1$ norm of $P_{1-is}$ is bounded by the same weight, and convolution of $P_{1/2-is}$ with derivatives of $P_{1/2}$ gives the required derivative bounds by scaling and Young's inequality. Thus $h=A f*\widetilde f$; normalize $p=f/\int f$ and $I=A(\int f)^2$. In particular
$$
g\ge1+A(1-\varepsilon)P_2,\qquad S\ge1+\rho A(1-\varepsilon)e^{-2|k|}.
$$
Radial data give radial $f$. This proves Theorem 2. The radius $A$ cannot be increased about this center in this norm: $h=0$ has distance $A$ and is Poisson.

## 5. Direct test of the original targets

In dimension two at $\rho=1$ take
$$
h(r)=\frac{e^{-\kappa r}}{2\pi r},\qquad
\widehat h(k)=(\kappa^2+|k|^2)^{-1/2},\qquad \kappa>0 .
$$
These are [ZT, (90)–(91)], including the reported numerical targets $\kappa=0.3,1$. The identity follows also by the radial Fourier transform. Set $I=1/\kappa$ and
$$
\widehat p(k)=\left(\frac{\kappa^2}{\kappa^2+|k|^2}\right)^{1/4}.
$$
This is a probability density's transform: mix heat kernels with Fourier transform $e^{-t|k|^2}$ over gamma time of shape $1/4$ and rate $\kappa^2$. Thus $h=I p*\widetilde p$, and $h$ is locally in $L^q$ for $1<q<2$. Theorem 1 applies. This is neither a contradiction of finite-size numerical accuracy nor a conclusion for $\kappa=0$, where the $L^1$ assumption fails.

## 6. Scope and comparisons

* [ZT] G. Zhang and S. Torquato, [§§VI.2–VII](https://arxiv.org/html/2004.02378#S7), Phys. Rev. E 101, 032124 (2020). [TW] S. Torquato and H. Wang, [§§II–III](https://arxiv.org/html/2207.05229), Phys. Rev. E 106, 044122 (2022), discuss positive temperature and stability. Our formulation quantifies over **all** potentials with absolutely integrable tails and the stated fixed-count DLR law, not just a bounded parametric family.
* [KLS] T. Kuna, J. L. Lebowitz and E. R. Speer, [Theorem 6.1 and §§6–7](https://arxiv.org/abs/math-ph/0612075), J. Stat. Phys. 129 (2007), obtain a finite-set Gibbs result under density reduction. L. Koralov's [continuum inverse theorem](https://arxiv.org/abs/0903.0433) uses a hard core. Neither setting permits the unrestricted local crowding responsible for the nonattainment above.
* [FHJ] F. Frommer, M. Hanke and S. Jansen, [inverse Henderson uniqueness](https://arxiv.org/abs/1903.03317); [FH] F. Frommer and M. Hanke, [variational framework](https://arxiv.org/abs/2204.09293), especially §4. Uniqueness at existing Gibbs data and variational reconstruction there are not existence for arbitrary realizable data. A. Sütő, [Ground state at high density](https://arxiv.org/abs/1004.5260), §§4–5, studies related stability conditions. The elementary stable-potential collapse test and Poisson entropy maximum are not themselves novelty claims. Here we derive both incompatible signs directly from fixed-count conditioning even without assumed stability or a priori core integrability, and exhibit an entire open set of realizable data with this obstruction.

No universal priority, nonintegrable-tail exclusion, or positive minimum ordinary experimental fitting error is asserted.
