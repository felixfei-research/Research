# Local equilibration for the one-dimensional FA-1f model at every vacancy density

Felix Dongting Fei · 17 December 2026

## Abstract

For nearest-neighbor FA-1f on $\mathbb Z$ and every vacancy density $q\in(0,1)$, the process approaches the reversible product law locally from every initial law that almost surely has a vacancy. The convergence is exponential when the nearest initial vacancy has an exponential distance tail. We prove a uniform finite-time estimate from one vacancy in a small linear cone. The proof first establishes uniform ballistic advance of each existing extremal vacancy by combining stationary front entropy with remote-block conditional equilibration, then uses the resulting gap estimates to control a final finite-ring comparison.



## Model and conclusions
We encode a vacancy by $1$. At each site of $\mathbb Z$ an independent rate-one clock proposes a fresh Bernoulli$(q)$ bit, applied only if at least one nearest neighbor is a vacancy. Set $p=1-q$, write $\mu$ for the Bernoulli$(q)$ product law, and call an interval *healthy* if it has no vacancy. The usual graphical construction has finite-speed coupling: for two processes using the same clocks in a common chart, a discrepancy initially at distance at least $L$ can affect a specified site by time $t$ only if a time-ordered nearest-neighbor clock path spans that distance. Counting paths and using the Poisson factorial bound makes this probability exponentially small in $L$ whenever $t/L$ is sufficiently small. Unions over $O(L)$ sites only change constants.

**Theorem 1.**
Fix $q\in(0,1)$ and a finite support for an observable $f$, with a chosen support center $x$. There exist $B,c,C>0$ depending on $q$ and the support such that
$$
 |\mathbb E_\eta f(\eta_t)-\mu(f)|\le C\|f\|_\infty e^{-ct}
$$
for all sufficiently large $t$ whenever the deterministic initial state $\eta$ has a vacancy within distance $t/B$ of $x$. Consequently local convergence holds for every initial law that almost surely has a vacancy. It is exponential when the initial distance to the nearest vacancy has an exponential tail.


The conclusions include both conjectures of Martinelli, Shapira, and Toninelli [4, Conjectures 1–2] for nearest-neighbor FA-1f on the line, including product initial laws of strictly positive vacancy density and a single seed. They also give the all-nonempty local convergence formulation of Głuchowski and Menz [3, Conjecture 1.1]. We do not assert a front law of large numbers, equilibration uniformly from arbitrarily remote seeds, or any extension to the noisy or higher-dimensional models. At high vacancy density, Mountford and Valle [5, Theorem 1.1 and Remark 1.2] already gave exponential local relaxation from a single vacancy and exponentially localized nearest-vacancy laws. The finite-volume equilibration method below is that of Blondel, Cancrini, Martinelli, Roberto, and Toninelli [1, Propositions 3.1–3.2]; the new step is the all-density vacancy control needed for that method.

## A uniform one-sided front estimate
**Lemma 1.**
If the initial state has rightmost vacancy $X_0$ at a finite location, then for constants $b,c,C>0$ depending only on $q$,
$$
 \mathbb P(X_t-X_0\le bt)\le Ce^{-ct}.
$$
The reflected statement holds for a finite leftmost vacancy. Both estimates hold uniformly over all initial states with the indicated extremum.


The all-$q$ finite-seed diameter and radius conclusions of [4, Theorem 6.2] do not give this uniform lower estimate for each prescribed front. At large $q$, much finer front results, including limiting speed and fluctuations, are known [2].

**Proof.**
Let $\xi_j$ denote the vacancy bit $j$ sites behind the rightmost vacancy, so $\xi_0=1$. This half-line environment is Feller. Its generator $G$ is the pinned local FA generator $G_{\rm loc}$, plus a push at rate $q$ inserting a vacancy at coordinate one, and a pop at rate $p\xi_1$ deleting that coordinate. These shifts change $X$ by $+1$ and $-1$, respectively. The drift is $a=q-p\xi_1$; for an invariant law $\rho$ write $v=\rho(a)$ and $\theta=-\log p$. Compactness gives invariant laws.

*Stationary finite-prefix entropy.*
Write $\rho_m$ for the first $m$ coordinates and $\mu_m$ for the corresponding product reference. Every finite-prefix state has positive mass: silence the shifts and realize a finite sequence of legal clock updates using the pinned vacancy (one can first make all prefix sites vacant and then heal to any target from right to left with the left neighbor still vacant). Such an event has positive probability uniformly in the exterior. Let $B_m$ be the entropy dissipation of the reversible local flips at sites $j<m$, and let $b_m$ be the contribution of the far endpoint. Stationarity of the expectation of $\log(\rho_m/\mu_m)$ gives zero total entropy production.

We use the local-flow estimates [4, Lemmas 2.14–2.15]. They apply to the pinned bulk and the single far endpoint: the local normalizations still have the Bernoulli detailed-balance ratios, and the rates use only the two neighbors. The endpoint flow asymmetry in prefix $m$ is bounded by the square root of the entropy dissipation at site $m$ measured in the larger prefix $m+1$. In addition, for $L>1$, $b_m$ is bounded above by $CL$ times the endpoint flow asymmetry plus $CL e^{-L}$. These estimates are statements about local flip flows; no invariance under spatial translation or under the local generator alone is required.

The shift contribution can be computed exactly. Write a prefix of length $m$ as $(u,s)$, with $|u|=m-1$. The push and paired pop flows are $A(u,s)=q\rho_m(u,s)$ and $D(u,s)=p\rho_{m+1}(1,u,s)$. Let $A_u,D_u$ be their totals over $s$, and $a_s,d_s$ their conditional last-bit laws. For $f_m=\rho_m/\mu_m$,
$$
 \log f_m(1,u)-\log f_m(u,s)
 =\log(D_u/A_u)+\theta-\log(a_s/\mu_1(s)).
$$
Hence, writing $J_{m-1}=\sum_u(A_u-D_u)\log(A_u/D_u)$ and denoting relative entropy by $K$, stationarity reads
$$
 0=-B_m+b_m+\theta v-J_{m-1}
       -q D_m+p D'_{m+1}-\sum_uD_u K(d_\cdot\mid a_\cdot).
 \tag{1}
$$
Here $D_m=\mathbb E_\rho K(\rho(\xi_m\in\cdot\mid \xi_{<m})\mid\mu_1)$, and
$D'_k=\mathbb E_\rho[\xi_1 K(\rho(\xi_k\in\cdot\mid \xi_{<k})\mid\mu_1)]$ for $k>1$. Indeed the last-bit contributions under the push and pop flows are obtained by expanding $\log(a_s/\mu_1(s))$; the cross entropy under the pop adds the last nonpositive term of (1). Both conditional entropy increments are uniformly bounded. The boundary estimate at fixed $L$ is also bounded, because the total local flow is bounded by a constant. It follows that $B_m+J_{m-1}$ is bounded. These nonnegative quantities increase with $m$ by log-sum (both shift totals are consistent marginal flows), so have finite limits $B_\infty,J_\infty$. Let $I_j$ be the limiting local dissipation at site $j$; then $\sum_j I_j=B_\infty<\infty$. The far-boundary estimate, first as $m\to\infty$ and then as $L\to\infty$, gives $b_m^+\to0$.

*Conditional remote equilibrium.*
Fix a block length $l$. Conditional on the entire prefix before a block $[j,j+l-1]$, its nonempty-sector local FA chain with healthy boundaries has conditional entropy dissipation tending to zero on average as $j\to\infty$. Indeed each of its allowed flips is a flip of the true local generator with exactly the same rate, since it is facilitated by a vacancy inside the block; the sum of the conditional productions is bounded by $\sum_{k=j}^{j+l-1}I_k$ by log-sum and conditioning. The block chain has two classes, the healthy state and the irreducible nonempty class. On the latter its reversible law is the conditioned product. Finite-simplex compactness and lower semicontinuity of the entropy production therefore show that the conditional block law tends in mean total variation to
$$
 w\delta_{\rm healthy}+(1-w)\mu_l(\,\cdot\,\mid\text{nonempty}),
 \tag{2}
$$
where $w$ is the actual conditional healthy probability. In detail, the zero-production set consists exactly of these mixtures by the equality condition in each transition; small production forces small distance to that set, and matching the healthy mass costs at most the same order of error.

For a block ending at $m$, the conditional entropy of the last bit in (2), averaged over earlier bits of the block, is zero unless the first $l-1$ bits are healthy. The probability of that event is $w+z$, where $z=(1-w)p^{l-1}q/(1-p^l)$; the last vacancy probability then is $z/(w+z)$. The binary entropy formula gives
$$
 \left|(w+z)K({\rm Bern}(z/(w+z))\mid\mu_1)-\theta w\right|
 \le C z(1+|\log z|).
$$
Conditional entropy on a fixed block is a continuous function on its finite simplex, including at zero masses. Thus, for fixed $l$, $D_m$ differs from $\theta\,\rho(\text{block ending at }m\text{ healthy})$ by $o_m(1)+O(l p^{l-1})$. The same holds for $D'_m$ with both quantities weighted by $\xi_1$, which lies in the earlier prefix once $m$ is large.

*Decorrelation in an extremal invariant law.*
Fix $l$ and let $F_M=M^{-1}\sum_{j=1}^M f_j$, where $f_j$ indicates the healthy block $[j,j+l-1]$. Each shift changes $F_M$ by $O(1/M)$, since the interior summands are translates; only the ends matter. Put $g_j=G_{\rm loc}f_j$. Its support is in $[j-1,j+l]$; away from the pinned end, it is a generator test supported away from the edge of this larger block. It has zero mean under either reversible component of that block. By (2), $\mathbb E_\rho|\mathbb E_\rho(g_j\mid\xi_{\le j-2})|\to0$. For $i+l\le j-2$, $g_i$ is measurable with respect to the conditioning prefix, so $|\rho(g_i g_j)|\to0$ uniformly in such $i$ as $j\to\infty$. Nearby pairs are only $O_l(M)$. Thus $\|GF_M\|_{L^2(\rho)}\to0$. The semigroup identity and stationarity give $\|P_tF_M-F_M\|_2\le t\|GF_M\|_2$ for fixed $t$ (these are cylinder functions in the generator domain). Every weak subsequential $L^2$ limit is invariant under $P_t$; if $\rho$ is extremal invariant, those limits are constant by stationary ergodicity. It follows that
$$
 \rho(\xi_1F_M)-\rho(\xi_1)\rho(F_M)\longrightarrow0,
$$
without needing convergence of the constant values.

Average (1) over $m$ up to $M$. Using the remote block estimate with the shifted endpoints and the last decorrelation, then letting $l\to\infty$, the upper limiting boundary term is nonpositive, and the combined increment $pD'_{m+1}-qD_m$ has Cesàro limit $-vd$ on every subsequence where the Cesàro mean of $D_m$ tends to $d$. To make this precise, for each fixed $l$ the replacement by block indicators has limiting error $O(l p^{l-1})$, and shifting the start or end by a fixed number changes the Cesàro mean by $o(1)$. The same estimates give $d\in[0,\theta]$. Dropping the extra nonpositive entropy term gives $B_\infty+J_\infty\le v(\theta-d)$. If $v\le0$, both nonnegative dissipations must vanish. Vanishing $B_\infty$ forces detailed balance for the transitions of any finite pinned prefix with a healthy condition at the far end: all such allowed rates equal the full rates on those states, and one may first measure dissipation in the longer prefix and project. That pinned finite chain is irreducible, so every prefix law is $\mu_m$. Then $v=q-pq=q^2>0$, a contradiction. All extremal invariant laws, hence all invariant laws by decomposition, have positive drift. Since the invariant set is compact and $a$ is a continuous cylinder function, the infimum $v_*$ of their drifts is positive.

*Uniform front probability.*
Expected empirical time laws $t^{-1}\int_0^t P_s(\xi,\cdot)\,\mathrm d s$ have only invariant weak limits along any sequences $t\to\infty$, uniformly in the moving initial state: telescoping against fixed time shifts and Feller continuity prove invariance. Hence some fixed $t_0$ gives expected advance at least $v_*t_0/2$ for every $\xi$. The absolute advance in a block of duration $t_0$ is bounded by a Poisson count of rate $p+q$ over that block. Taylor's formula with its uniform exponential moment yields $\mathbb E_\xi e^{-\lambda(X_{t_0}-X_0)}\le r<1$ for some sufficiently small fixed $\lambda>0$. Iterating by the Markov property proves the asserted lower-tail bound at the block endpoints, and a remaining fraction of a block contributes at most a bounded exponential moment. Reflecting proves the other side.
□

## From one vacancy to dense local seeds
Write $B_l(x)=[x-l,x+l]\cap\mathbb Z$ (or its cyclic version). Fix a small positive time coefficient $a_0$, put $b_0'=1/4$, and then choose $e>0$ so small that $2e$ is less than $a_0$ times the lower-front speed in Lemma 1. We claim that a vacancy initially in $B_{(1+e)l}(x)$ implies
$$
 \mathbb P_\eta\bigl(B_l(x)\text{ is healthy at }a_0l\bigr)
 \le Ce^{-cl}
 \tag{3}
$$
uniformly for large $l$. If there is a vacancy in $B_{(1-b_0')l}(x)$, follow a marked vacancy. Whenever the marked site heals, choose one of the vacant neighbors which allowed it to heal as the successor. The mark jumps by one at predictable rate at most $p$, so the number of jumps is dominated by a Poisson variable of mean $pa_0l$; the mark stays in the target ball except with exponentially small probability.

Otherwise choose the nearest vacancy on a side that has one within $(1+e)l$, say $y\le x-(1-b_0')l$. In a comparison initial state delete all vacancies to the right of $y$. These changed sites are at least as far as $x+(1-b_0')l$, by the central healthy gap and the nearest choice on the left. The comparison has rightmost vacancy $y$. By Lemma 1 it reaches at least $x-l$ by time $a_0l$ except with exponentially small probability. The rightward clock count also bounds its position then by $y+b_0'l\le x-l/2$ with an exponential error if $a_0$ is small enough. Finite-speed coupling on $[x-l,x-l/2]$ transfers this vacancy back to the true process; reflection handles the other case. This proves (3), with no attractiveness assumption.

Set $l_j=(1+e)^jl$, $t_0=t$, and successively $t_{j+1}=t_j-a_0l_j$ until the remaining $t_J<a_0l_J$. Conditional application of (3) at each step gives
$$
 \mathbb P_\eta\bigl(B_l(x)\text{ healthy at }t\bigr)
 \le \sum_{j<J} Ce^{-cl_j}
    +\mathbb P_\eta\bigl(B_{l_J}(x)\text{ healthy at }t_J\bigr).
$$
Since $l_J=l+(e/a_0)(t-t_J)$, we have $l_J\ge[l+(e/a_0)t]/(1+e)$, with a weak inequality at the stop sufficient here. If the initial state has a vacancy within $b_0t$ of $x$, with $b_0<(1-b_0')e/[a_0(1+e)]$, that vacancy is in the central portion of the terminal ball. The marker estimate over the residual time bounds the terminal probability by $Ce^{-cl_J}$. Summing the geometric scales gives a $Ce^{-c'l}$ gap estimate in this linear cone.

We will also need the corresponding all-time gap estimate on a finite ring of size $M$. Suppose every ring site initially has a vacancy at cyclic distance at most $l/10$. The bound $Ce^{-cl}$ holds for the probability $B_l(x)$ is healthy at any $u\le \Delta+1/M$, provided $l+(e/a_0)(\Delta+1/M)\le c_0 M$ for small enough fixed $c_0$. Indeed each one-step comparison can be lifted to an integer chart centered at $x$ with initial state periodically extended, agreeing on clocks in an injective chart and using independent clocks outside it. All intermediate radii are at most $c_0M$, and the time windows are $a_0l_j$, so the finite-speed error per step is $Ce^{-cl_j}$. The terminal marker now starts within $l/10$ and again gives the same bound. This uses the exact ring generator, not a monotonicity or pinned-wall comparison.

## Local equilibration in the final light cone
Let the final time interval be $\Delta=\delta t$ for a small fixed $\delta>0$, and choose a ring of size $M$ comparable to $D\Delta$, with $D$ a sufficiently large constant. Identify its sites with an integer interval centered at the support center $x$. Over the final $\Delta$, if the ring starts from the restriction of the true configuration, finite speed couples the ring and line at the observable support except with error $Ce^{-c\Delta}$. Take $l=\epsilon\Delta$, with $\epsilon>0$ to be chosen small. At time $t-\Delta$, the line cone estimate and a union bound over $O(M)$ sites ensure that the ring starts with a vacancy within cyclic distance $l/10$ of every site, except with probability $Ce^{-ct}$. Here take $B$ large and $\delta$ small enough (after fixing $D$) so all these test centers lie within $b_0(t-\Delta)$ of the original seed. At a site near the cut, test a ball of radius $l/40$ with its center moved slightly inward, so the ball lies wholly in the integer interval and every point of it remains within $l/10$ of the site. Floors and rounding are absorbed in the fixed margins. The large choice of $D$ ensures the ring gap lemma's upper time/radius condition.

Partition the ring into consecutive blocks with lengths between $5l$ and $10l+O(1)$. Let $A$ require at least two vacancies per block and $\widehat A$ at least one. Two disjoint balls $B_l$ fit in each block, so the ring gap lemma bounds $\sup_{u\le\Delta+1/M}\mathbb P(\eta_u\notin A)$ by $C(M/l)e^{-cl}$, uniformly starting from the good dense states. This also controls any exit by time $\Delta$. At the first exit the conditional probability of no clock anywhere for time $1/M$ is $e^{-1}$; hence the expected occupation time outside $A$ up to $\Delta+1/M$ is at least $e^{-1}/M$ times the exit probability. Integrating the single-time estimate bounds that probability by $CM(\Delta+1)(M/l)e^{-cl}$.

Until exit from $A$, the ring agrees under the same clocks with the chain that suppresses any transition leaving $\widehat A$. The latter is reversible for the product measure conditioned on every block being nonempty. Its form dominates that of independent FA blocks with healthy boundaries and one or more vacancies. The spectral gaps of these blocks are bounded below uniformly at each fixed $q>0$ [1, Section 6]. The finite-chain comparison between log-Sobolev constant, inverse gap, and $1+\log(1/\pi_{\min})$ gives an upper bound $Cl$ for the log-Sobolev constant of each block. Product tensorization and Dirichlet-form domination give the same for the restricted chain, with gap uniformly bounded below by $\gamma>0$. Its minimum stationary mass is at least $e^{-CM}$.

By the hypercontractive and gap estimate of [1, Proposition 3.2], the error for a centered bounded observable from any state in $\widehat A$ is bounded by
$$
 2\|f\|_\infty\exp\bigl\{-\gamma\Delta/2+CM e^{-c\Delta/l}\bigr\}.
$$
Choose $\epsilon$ small after $D$ so the last term in the exponent is at most $\gamma\Delta/4$. Conditioning each product block on nonemptiness changes the ring product measure by at most the sum of their healthy probabilities, also exponentially small. The exit, initialization and graphical errors are all exponential, since $\Delta=\delta t$ and $l=\epsilon\Delta$ with fixed positive constants. This proves the deterministic estimate in Theorem 1. To average over an initial law, add $2\|f\|_\infty$ times the probability that its nearest vacancy is farther than $t/B$. This probability tends to zero for every almost surely nonempty law, and is exponential under the stated distance-tail assumption.

## References

1. O. Blondel, N. Cancrini, F. Martinelli, C. Roberto, and C. Toninelli, Fredrickson–Andersen one spin facilitated model out of equilibrium, [arXiv:1205.4584](https://arxiv.org/abs/1205.4584).

2. O. Blondel, A. Deshayes, and C. Toninelli, Front evolution of the Fredrickson–Andersen one spin facilitated model, [arXiv:1803.08761](https://arxiv.org/abs/1803.08761).

3. M. Głuchowski and G. Menz, Ergodicity without monotonicity: patch-positive spin systems, [arXiv:2611.17861v4](https://arxiv.org/abs/2611.17861v4), Conjecture 1.1.

4. F. Martinelli, A. Shapira, and C. Toninelli, Long time behaviour of one facilitated kinetically constrained models: results and open problems, [arXiv:2510.20461](https://arxiv.org/abs/2510.20461).

5. T. Mountford and G. Valle, Exponential convergence for the Fredrickson–Andersen one-spin facilitated model, *J. Theoret. Probab.* **32** (2019), 282–302. [arXiv:1609.01364](https://arxiv.org/abs/1609.01364).
