# Exact Strict Persistence of Integrated Random Walks under Finite Variance

Felix Dongting Fei · 17 December 2026

**Abstract.** For a centered nondegenerate increment law of finite variance, we prove the exact $n^{-1/4}$ survival asymptotic for the integrated random walk killed on nonpositive height, including walks on a lattice and singular increment laws. The normalized conditional endpoint has the Kolmogorov meander law, and the prefactor uses the original Denisov–Wachtel harmonic normalization. A scale-dependent variance in the harmonic test makes its discrete defect summable under a second moment alone.

## Statement
Let the independent identically distributed increments $X_i$ have mean zero and variance one (positive finite variance reduces to this by scaling both coordinates). From $z=(a,v)$, put $S_0=v,A_0=a$, $S_j=v+\sum_{\ell\le j}X_\ell$, $A_j=a+\sum_{\ell\le j}S_\ell$, and $Z_j=(A_j,S_j)$. Set
$
 E=(0,\infty)\times\mathbb R,\quad \tau=\inf\{j\ge1:A_j\le0\},\qquad
 D_t(a,v)=(t^{3/2}a,t^{1/2}v).
$
A start in $E$ is reachable if it can visit $(0,\infty)\times(0,\infty)$ with positive probability before killing, allowing the initial point. We include the start $(0,0)$ under the displayed first-step convention. Let $h$ be the positive continuous-time killed Kolmogorov harmonic function with the normalization of [3], (4); it has homogeneity $h(D_tz)=t^{1/4}h(z)$. Let $\kappa_B$ be its Brownian survival constant in [3], (5), and $\mathcal M$ the unit-time endpoint law of the Kolmogorov meander of [1].

**Theorem.**
For every centered increment law of variance one and every fixed reachable start $z$ or the origin, $V(z)=\lim_{n\to\infty}\mathbb E_z[h(Z_n);\tau>n]$ exists, is finite and strictly positive, and for bounded continuous $F:\mathbb R^2\to\mathbb R$,

$$
n^{1/4}\mathbb E_z[F(D_{1/n}Z_n);\tau>n]
   \longrightarrow \kappa_B V(z)\,\mathcal M(F).\tag{1}
$$

The function $V$ is harmonic for the killed transition. In particular the survival probability is asymptotic to $\kappa_B V(z)n^{-1/4}$.


This answers the finite-variance expectation following [3], (3); their Theorem~1 obtains the exact equivalent and endpoint law assuming a moment of order $2+\delta$. Vysotsky [4] proved exact earlier equivalents under more specific laws. Dembo–Ding–Gao [2] give persistence bounds; the final lower-bound theorem has additional one-sided assumptions. The endpoint meander here should not be read as a claim of functional convergence of the conditioned walk under these assumptions, a positivity-conditioned bridge result, or a theorem for weak rather than strict survival.

## Free concentration and a tuned test
The free pair $Z_j$ satisfies the unit-box concentration bound $C(1+j)^{-2}$, uniformly in the start and box center; the original concentration method is [3], Lemmas~8–9. For completeness, let $\varphi$ be the characteristic function of $X$, take $U=X-X'$ for an independent copy, and fix $0<b<B$ with $p=\mathbb P(U\in[b,B])>0$. From $|\varphi(t)|^2=1-2\mathbb E\sin^2(tU/2)$, exponential bounding and Jensen bound the product modulus $\prod_{\ell=1}^j|\varphi(u+\ell w)|$ by
$
 \mathbb E\!\left[\exp\!\left(-p\sum_{\ell=1}^j\sin^2((u+\ell w)U/2)\right)
                      \,\middle|\, U\in[b,B]\right].
$
Use a nonnegative squared-sinc product majorant of any unit box, with Fourier support in a sufficiently small cube that the frequencies after scaling by $U/(2\pi)$ have modulus at most $1/10$. For each such $U$, if a linear phase leaves $(-1/2,1/2)$, the arithmetic [3], Lemma~8 bounds the sum of squared distances to integers below by $cj-C$. Otherwise the sum is the ordinary quadratic form $\sum_\ell(\tilde u+\ell\tilde w)^2$, whose Gram determinant is of order $j^4$. Integrating gives $O(j^{-2})$, uniformly because $U\ge b$. Hence a radius-$R$ anisotropic box (coordinate widths $O(R^3)$ and $O(R)$) has probability at most $C\min(1,R^4/(1+j)^2)$ for $R\ge1$. This argument does not require a density or a lattice span.

Put $r=r(a,v)=(1+a^2+v^6)^{1/6}$. For $s$ in a fixed compact subinterval of $(0,1]$, write $h_s(a,v)=h(a/s,v/s)$, so
$
 v(h_s)_a+\tfrac12 s^2(h_s)_{vv}=0 .
$
Extend $h_s$ by zero across $a=0$ in the negative-velocity sector. The explicit formula [3], (4) gives the weighted derivative bounds

$$
|\partial_a^i\partial_v^j\partial_s^l h_s(a,v)|
       \le C r^{1/2-3i-j}\qquad (r\ge2)\tag{2}
$$

for the finitely many derivatives below, including two in $a$, three in $v$, and their needed mixed derivatives. Here $\partial_s$ has weighted degree zero. To check boundary uniformity on a weighted unit annulus, for $v<0$ at $a=0$ the formula and derivatives vanish exponentially as $a\downarrow0$. For $v>0$, the confluent function has integral
$
 U(q,4/3,W)=\frac{1}{\Gamma(q)}
  \int_0^\infty e^{-Wt}t^{q-1}(1+t)^{1/3-q}\,dt ,
 \qquad q>0.
$
Changing to $Wt$ gives smooth bounded derivatives of the amplitude in $1/W\ge0$ near zero, after removing the explicit leading $W^{-q}$. Together with the prefactors of $h$ this gives the boundary derivatives. At $v=0,a>0$ use smoothness of the positive-height harmonic function. Homogeneity then gives (2). It also gives $h_s\le Cr^{1/2}$, and $h_s\ge cr^{1/2}$ on compact positive-height scaled sets and in the positive-velocity sector with $a/r^3$ sufficiently small and $v/r$ bounded below.

Take a small fixed $c>0$ and a smooth cutoff $\chi=1$ on $[0,c]$, zero on $[2c,\infty)$, with values in $[0,1]$. Use the scale-dependent variance
$
 s(r)^2=\mathbb E[X^2\chi(|X|/r)]
$
for large $r$, extended smoothly and positively at bounded radii so $s$ is bounded away from zero and at most one. Set $H(a,v)=h_{s(r)}(a,v)$ in $E$ for large $r$, with a nonnegative bounded adjustment at bounded radii, and set $H=0$ on killed states. The derivatives $s^{(j)}(r)$ for $1\le j\le3$ are bounded by $Cr^{-j}\Delta_r$, with $\Delta_r=\mathbb E[X^2;cr\le|X|\le2cr]$; this follows by differentiating the cutoff and then the square root, using total variance one. In particular $s(r)\to1$, and $H(D_tz)/t^{1/4}\to h(z)$ uniformly on compact subsets of $E$.

For $\Psi_x(a,v)=(a+v+x,v+x)$, the one-step killed defect is
$
 f(z)=\mathbb E[H(\Psi_X z);\ a+v+X>0]-H(z).
$
We claim for large $r=r(z)$

$$
\begin{gathered}
 |f(z)|\le C r^{-3/2}\eta(r),\\
 \eta(r)=r^{-1}+r^{-1}\mathbb E[|X|^3;|X|\le cr]
       +r\mathbb E[|X|;|X|>cr]+\Delta_r,
\end{gathered}\tag{3}
$$

and $\sum_{\ell\ge0}\sup_{2^\ell\le r\le2^{\ell+1}}\eta(r)<\infty$.
Indeed, for $|x|\le cr$, the segment from $z$ to $\Psi_xz$ has comparable radius. If it crosses the wall, then $a=O(r)$, the large radius comes from negative velocity, and the segment stays in the sector with the smooth zero extension. Taylor expansion, first in the height displacement and then in velocity, yields

$$
\begin{gathered}
H(\Psi_xz)-H(z)
   =(v+x)H_a+xH_v+\tfrac12x^2H_{vv}\\
 \quad+O\bigl(r^{-11/2}(v+x)^2+r^{-7/2}|x||v+x|
                           +r^{-5/2}|x|^3\bigr).
\end{gathered}\tag{4}
$$

The derivative weights follow from (2) and differentiation of the radius; at the base point $H_a-(h_s)_a=O(r^{-5/2}\Delta_r)$ and $H_{vv}-(h_s)_{vv}=O(r^{-3/2}\Delta_r)$. Here $r_a=O(r^{-2})$, $r_v=O(1)$, and $r_{vv}=O(r^{-1})$. Thus the frozen generator cancels after averaging, up to the shell variance (the discrepancy between the sharp truncation at $cr$ and $s(r)^2$). The omitted mean of the truncated $x$ factors is bounded by $\mathbb E[|X|;|X|>cr]$, since $\mathbb E X=0$. Large jumps cost at most $Cr^{-1/2}\mathbb E[|X|;|X|>cr]$ by $H(\Psi_xz)\le C(r+|x|)^{1/2}$, and the omitted deterministic transport term is covered by the same bound. The first two remainder terms in (4) average to $O(r^{-5/2})$ using the first and second moments; the last is the truncated third moment of (3). This proves the claim. Its dyadic summability follows by geometric summation inside expectation: for a fixed jump $x=|X|$, the sums of $x^3/2^\ell$ for $2^\ell\gtrsim x$, of $2^\ell x$ for $2^\ell\lesssim x$, and of $x^2$ over the bounded number of cutoff-shell indices are all $O(1+x^2)$. At bounded radius $f$ is bounded. The shell variance, rather than the full second-moment tail, is essential here.

## Bootstrap survival bound and harmonic normalization
For $N$ fixed write $M_N(z)=\sup_{0\le j\le N}(1+j)^{1/4}\mathbb P_z(\tau>j)$. The Markov property at $\lfloor j/2\rfloor$ and free concentration show

$$
\mathbb P_z(\tau>j,\ r(Z_j)\le R)
 \le C M_N(z)(1+j)^{-1/4}
        \min(1,R^4/(1+j)^2)\tag{5}
$$

for $R\ge1,j\le N$. Sum in $j$, splitting at $R^2$: the result is $C M_N(z)R^{3/2}$. Using dyadic shells with (3), the time sum of the absolute defect beyond a fixed $R_0$ is bounded by $\epsilon_0(R_0)M_N(z)$, where $\epsilon_0(R_0)\to0$. Inside $R_0$, the free rather than killed box bound gives a uniformly bounded time sum $C(R_0)$. The defect telescoping identity therefore gives

$$
\sup_{j\le N}\mathbb E_z[H(Z_j);\tau>j]
       \le H(z)+C(R_0)+\epsilon_0(R_0) M_N(z).\tag{6}
$$


Here is the exceptional-endpoint estimate needed to close this inequality. When $n\ge C_0 r(z)^2$, decompose $[0,n]$ into dyadic time blocks of length $O(n2^{-j})$, with positive left endpoints of order $n2^{-j}$, and at most two initial steps. Assign centered velocity oscillation tolerance proportional to $L\sqrt n\,2^{-j\theta}$ in block $j$, where $0<\theta<3/8$, so that the tolerances sum to at most $L\sqrt n/2$. On the event of survival to time $n$, survival to the left endpoint is necessary, and independent of the subsequent centered increments in that block. Its probability is bounded by $CM_N n^{-1/4}2^{j/4}$; the probability of excess oscillation is $CL^{-2}2^{-j(1-2\theta)}$ by the maximal inequality. The exponents sum geometrically. For the initial steps use $CL^{-2}n^{-1+2\theta}\le CL^{-2}n^{-1/4}$. The initial velocity is absorbed by taking $C_0$ large. Thus

$$
\mathbb P_z(\tau>n,\ \max_{i\le n}|S_i|>L\sqrt n)
       \le C L^{-2}M_N(z)n^{-1/4}\qquad(L\ge1).\tag{7}
$$

On the complement, height is at most $|a|+n\max|S_i|$; this gives the same tail bound for $r(Z_n)$ beyond $C(1+L)\sqrt n$. Integration of that bound yields

$$
\mathbb E_z[(1+r(Z_n)^{1/2});\tau>n,\ r(Z_n)>C(1+L)\sqrt n]
       \le C L^{-3/2}M_N(z).\tag{8}
$$

The identical weighted bound applies when the velocity-maximum event of (7) is used instead: $r(Z_n)^{1/2}\le Cn^{1/4}(1+\max|S_i|/\sqrt n)^{1/2}$.

For the wall slab $|S_n|\le L\sqrt n,\ 0<A_n\le\delta n^{3/2}$, cover it by $O(\delta L n^2)$ unit boxes for fixed $\delta,L$ and all sufficiently large $n$. Free concentration on the last half-block, times survival through the first half, bounds this contribution by $C\delta L M_N(z)n^{-1/4}$. Combining with (7), the remaining endpoints lie in a compact scaled rectangle with height at least $\delta$, where $H(Z_n)\ge c_{\delta,L}n^{1/4}$. Choose $L$ large and then $\delta$ small so the two exceptional survival coefficients sum to at most $M_N(z)/4$ after multiplication by $n^{1/4}$. Hence the survival term is bounded by $C_{\delta,L}\mathbb E_z[H(Z_n);\tau>n]+M_N(z)/4$. For $n<C_0r(z)^2$, or bounded $n$ below the slab-cover threshold, the trivial bound suffices. Choose $R_0$ in (6) so that $C_{\delta,L}\epsilon_0(R_0)\le1/4$ and absorb the resulting terms. Uniformly in $N,z$ we obtain

$$
M_N(z)\le C(1+r(z)^{1/2}).\tag{9}
$$

In particular the absolute defect is summable along killed paths in expectation. The telescoping identity gives $V_H(z)=\lim_n\mathbb E_z[H(Z_n);\tau>n]$ and
$
 |V_H(z)-H(z)|\le C(R_0)+C(1+r(z)^{1/2})\epsilon_0(R_0).
$
Harmonicity follows by the Markov property and dominated convergence: the finite-$n$ expectations are bounded by $C(1+r^{1/2})$ by (6) and (9), and this bound is integrable at the first step. The last comparison proves positivity at large radius on sectors with $h_s\ge c r^{1/2}$, first choosing $R_0$ large enough. From any reachable interior start one can then take finitely many successive positive increments in a fixed $[b,2b]$ of positive probability. For many such increments, $S_j$ is of order $j$, $A_j$ of order $j^2$, so $S_j/r(Z_j)$ is bounded below and $A_j/r(Z_j)^3\to0$. These endpoints lie in the positive-velocity sector just discussed. Harmonicity propagates positivity to the starting state.

Finally $V_H=V$ in the original normalization. By (2), $|H-h|\le o_R(1)r^{1/2}$ for $r\ge R$. The tail bound and (9) give bounded $\mathbb E_z[r(Z_n)^{1/2};\tau>n]$ uniformly in $n$ for any fixed start. At $r\le R$ the difference in expectations tends to zero by the free concentration estimate. Hence $\mathbb E_z[H(Z_n)-h(Z_n);\tau>n]\to0$.

## The Brownian endpoint and transfer
We detail the small-start Brownian comparison needed at a compact positive-height set, including velocities of either sign. For $x>0,y>0$, the survival ratio for the Kolmogorov diffusion converges as $(x,y)\to(0,0)$ by Brownian scaling and the uniform [3], Lemma~15; continuity at each $x>0$ extends the bound and asymptotic to $y=0$. The survival event is continuous in initial coordinates under common Brownian driving because the minimum over the time interval has no atom at zero: a boundary contact without crossing would require zero derivative as well, excluded by the standard nondegenerate Gaussian level-crossing lemma off time zero, and the terminal height has a continuous density.

For nonnegative $y$ use an auxiliary increase $y'=\max(y,x^{2/3})$. This ensures the small-start restriction of [1], Proposition~1, since $\log(1/y')=O(\log(1/\max(x^{1/3},y')))$; if increased, both $y/x^{1/3}$ and $y'/x^{1/3}$ tend to zero. Thus $h(x,y')/h(x,y)\to1$ by the scaling formula and continuity of $h(1,\cdot)$ at zero. The lifted conditional Brownian law converges to the meander; the original survival event is contained in the lifted one under common driving, and their probabilities have ratio tending to one. The deterministic trajectory difference tends uniformly to zero as well. For bounded continuous endpoint tests, tightness of the lifted law and uniform continuity on compacts therefore imply the same conditional endpoint limit for the lower start. This applies also with remaining time tending to one, by scaling. The sequential argument yields uniformity for the compact-scaled starts used below.

For negative velocities in a compact set with positive height and $h$ bounded below, run the unscaled Brownian process until velocity first reaches zero, or until killing. As long as the velocity is negative, the height is bounded above by its initial compact bound $A_*$. On each unit interval there is a fixed positive probability that the future Brownian increment stays below $-4(A_*+1)$ on the last half interval; if not previously killed or stopped, this forces killing. Hence the surviving time without this first zero-velocity hit has a uniform geometric tail in unit intervals. The positive killed harmonic martingale, bounded while velocity is negative by $C A_*^{1/6}$, gives
$
 \mathbb E_z[h(A_{T_0},0);T_0<\tau^{\rm bm}]=h(z).
$
Brownian scaling by $D_\epsilon$ multiplies the stopping time by $\epsilon$ and the height by $\epsilon^{3/2}$. The contribution from scaled hitting times exceeding $\sqrt\epsilon$ is exponentially small, even divided by $\epsilon^{1/4}$. At the hit use the preceding zero-velocity result uniformly from height at most $A_*\epsilon^{3/2}$, and remaining time tending to one. Integrating with the harmonic stopping identity proves, for any compact $C\subset E$ and bounded continuous $F$,

$$
\frac{\mathbb E_{D_\epsilon z}^{\rm bm}
     [F(Z^{\rm bm}_{1-\epsilon});\,\tau^{\rm bm}>1-\epsilon]}
      {\epsilon^{1/4}h(z)}
       \longrightarrow \kappa_B\mathcal M(F)
 \quad\text{uniformly in }z\in C.\tag{10}
$$


To transfer, split the walk at $k=\lfloor\epsilon n\rfloor$, for fixed $0<\epsilon<1/2$. In the compact rectangle $\delta\le A_k/k^{3/2}\le L+1$, $|S_k|/\sqrt k\le L$, put $z'=D_{1/k}Z_k$. Finite-variance Donsker and convergence of the integrated Riemann sums, with deterministic initial translations, give uniform convergence of the killed endpoint expectations after $k$ to those starting at $D_\epsilon z'$ at time $1-\epsilon$. Uniformity follows by sequential compactness and the Brownian boundary continuity just described: any sequence in this compact set has a convergent subsequence of initial points. Dividing by $H(Z_k)/k^{1/4}\to h(z')$, bounded below on the compact set, shows that the remaining expected contribution multiplied by $n^{1/4}/H(Z_k)$ converges uniformly to the Brownian ratio of (10). At fixed $\epsilon$ the approximation error multiplied by the surviving mass is harmless by (9).

Outside the rectangle, use the uniform all-start survival bound (9) for the remaining walk. Its normalized contribution is bounded by $C\|F\|_\infty\mathbb E_z[1+r(Z_k)^{1/2};\tau>k,\text{ outside}]$. The same estimate bounds the omitted $H$ mass, and (8) and the wall slab bound give, as $k\to\infty$, at most $C_z(L^{-3/2}+\delta L^{3/2})$. First take $L$ large and $\delta$ small, then $\epsilon$ small to use (10), and then $n\to\infty$, where $\mathbb E_z[H(Z_k);\tau>k]\to V(z)$. This proves (1) from an interior fixed start. At the origin only a positive first increment survives, producing state $(X,X)$. Integrate the conditional result over this first step; the bound $C(1+|X|^{1/2})$ from (9) is integrable, and the harmless one-step normalization change follows by tightness. Then $V(0,0)=\mathbb E[V(X,X);X>0]>0$, since there are positive steps with positive probability. This proves the asserted start and completes the theorem.

## References

1. [Bär, Duraj and Wachtel, Invariance principles for integrated random walks conditioned to stay positive](https://arxiv.org/abs/2007.13211).
2. [Dembo, Ding and Gao, Persistence of iterated partial sums](https://doi.org/10.1214/11-AIHP452).
3. [Denisov and Wachtel, Exit times for integrated random walks](https://doi.org/10.1214/13-AIHP577).
4. [Vysotsky, Positivity of integrated random walks](https://doi.org/10.1214/12-AIHP487).
