# Spatial Averages at the Hardy Threshold for the Stochastic Heat Equation

Felix Dongting Fei · 17 December 2026; revised 24 December 2026

**Abstract.** We establish quantitative central limit estimates for ball averages of the existing Wiener-chaos solution of the stochastic heat equation with inverse-square spatial covariance at the Hardy coupling. The short-time regime has quantitative Wasserstein convergence to a Gaussian. The diffusive-scale mass is strictly positive and nonconstant, and the long-time regime has extinction in probability. We also construct an explicit Brownian coupling for the entire short-time fluctuation path, uniform in outer probability, with continuous interpolants converging in path space. No uniqueness of the endpoint equation is used.

## Statements and normalization
Let $d\ge3$, $a=(d-2)/2$, and let $F$ be white in time with spatial covariance $|x-y|^{-2}$. Write $u_t(f)$ for the existing ordered Wiener-chaos solution of
$
 du=\tfrac12\Delta u\,dt+a u\,dF,\qquad u_0(dx)=dx,
$
tested against $f$. This is the boundary solution of Mueller–Tribe [4], Remark 3, with the convention of Kuzgun–Tao [2], (1.1), (2.4), (2.6). Let $B_R=\{x\in\mathbb R^d:|x|<R\}$, write $u_t(B_R)=u_t(\mathbf 1_{B_R})$, and put
$
 \sigma_d^2=a^2\int_{B_1}\int_{B_1}|x-y|^{-2}\,dx\,dy .
$
Mueller–Tribe [4], Remark 3 already announce the endpoint versions of their Theorems 2 and 3 for the chaos solution, including local extinction and fixed-time full support. Kuzgun–Tao [2], Remark 1.3 leave the endpoint ball-average CLT open and expect the other two regimes. We give direct proofs of positivity and extinction; the quantitative CLT and uniform Brownian approximation are the new fluctuation results. Their separate quantitative subcritical question in Remark 1.4 is not claimed here. Dunlap–Hairer–Li [1] treat a different long-range weak-noise scaling; the one-dimensional space-time-white-noise results of Milesis–Li [3] concern a different, pointwise model.

**Theorem 1.**
For $t_R>0$ with $L_R=R/\sqrt{t_R}\to\infty$, the law of
$
 \frac{u_{t_R}(B_R)-|B_R|}{\sqrt{t_R}\,R^{d-1}}
$
converges to $N(0,\sigma_d^2)$. Its $W_2$ distance has upper bound $C L_R^{-1/2}$ for $d=3$, $C L_R^{-1}\sqrt{\log L_R}$ for $d=4$, and $C L_R^{-1}$ for $d\ge5$, for $L_R\ge2$. For $t_R=qR^2$ with fixed $q>0$, $R^{-d}u_{t_R}(B_R)$ has exactly the law of $u_q(B_1)$, which is strictly positive almost surely and nonconstant. For $t_R/R^2\to\infty$, $R^{-d}u_{t_R}(B_R)\to0$ in probability.


**Theorem 2.**
There is a version with continuous vague paths of positive Radon measures. On any fixed interval $[0,T]$, put
$
 X_R(t)=R^{1-d}(u_t(B_R)-|B_R|),\qquad
 W_R(t)=aR^{1-d}\int_0^t\!\int_{B_R} F(ds,dx).
$
The process $W_R$ is Brownian with variance coefficient $\sigma_d^2$ for each $R$. The supremum of $|X_R-W_R|$ on $[0,T]$ is $O_{\mathbb P^*}(R^{-1/2}\sqrt{\log R})$ if $d=3$, and $O_{\mathbb P^*}(R^{-1/2})$ if $d\ge4$, where $\mathbb P^*$ denotes outer probability. For any deterministic time meshes of maximal spacing tending to zero, the continuous linear interpolants of the sampled $X_R$ converge in law in $C[0,T]$ to this Brownian law and approximate $X_R$ uniformly in outer probability. For $t_R=o(R^2)$, the analogous assertions for time $t_Rt$ and normalization $(\sqrt{t_R}R^{d-1})^{-1}$ hold with $R$ replaced in the error rates by $L_R$.


The raw ball path is not asserted continuous, and the statements concern only the specified chaos solution, not every possible solution law at or beyond the Hardy threshold.

## Endpoint second moments and the short-time CLT
Let $Z$ be Brownian motion with generator $\Delta$ started at $z$, and write $r=|z|>0$,
$
 A_t=a^2\int_0^t |Z_s|^{-2}\,ds,\qquad M_t(z)=\mathbb E_z e^{A_t}.
$
The ordered isometry gives the $n$-th chaos variance for $u_t(f)$ by integrating $f(x)f(y)\mathbb E_{x-y}(A_t^n)/n!$. Indeed the two Brownian paths have difference generator $\Delta$, and the ordered integral of the product of inverse squares is the unordered time power divided by $n!$. For nonnegative $f$ Tonelli applies before finiteness; bounds for $|f|$ justify testing signed $f$.

At the endpoint $h(z)=|z|^{-a}$ satisfies $\Delta h+a^2|z|^{-2}h=0$ off zero. The annular killed transform (bounded drift before annular exit) changes the radial generator to $\partial_{rr}+r^{-1}\partial_r$, since $d-1-2a=1$. More explicitly, with $\tau$ the annular exit, $\mathbb E_z[e^{A_t};\tau>t]=h(z)\mathbb E^h_z[h(Z_t)^{-1};\tau>t]$. The radial laws before exit are the original $d$-dimensional and the transformed two-dimensional radial Brownian motions, both with generator normalization $\Delta$. Neither hits zero nor explodes from $r>0$, so the increasing annuli give
$
M_t(z)=r^{-a}\mathbb E|r e_1+\sqrt2\,B_t^{(2)}|^a
 \le C_a(1+t^{a/2}r^{-a}).\tag{1}
$
Here $B^{(2)}$ is standard two-dimensional Brownian motion. Since $a<d$, the tested chaos series converges in $L^2$ for bounded compactly supported tests, also for the ball indicator. Its mean is $\int f$.

At $t=1$, set $G(z)=M_1(z)-1-\mathbb E_z A_1$. It is nonnegative and bounded at $r\le2$ by $C(1+r^{-a})$. For $r>2$, stop on first reaching radius $r/2$. Without a hit, $e^{A_1}-1-A_1=O(r^{-4})$. Up to the hit, the deterministic pre-hit exponential factor is at most $e^{4a^2/r^2}$. On the hit event the strong Markov property and (1) bound the remaining exponential conditional mean by a constant, and the hit has probability $O(e^{-cr^2})$ by the Gaussian maximal inequality. Thus $G(z)\le Cr^{-4}$ there. The same argument with $e^{A_t}-1$ gives for $0\le t\le T$
$
M_t(z)-1\le C_T(1+r^{-a})\ (r\le1),
 \qquad M_t(z)-1\le C_T r^{-2}\ (r>1).\tag{2}
$

For $L\ge2$, the variance of the higher chaoses of $L^{1-d}u_1(B_L)$ is bounded by $CL^{2-d}\int_{|z|\le2L}G(z)\,dz$. It is $O(L^{-1})$ in dimension $3$, $O(L^{-2}\log L)$ in dimension $4$, and $O(L^{-2})$ in all higher dimensions. The first chaos is Gaussian. Its variance differs from $\sigma_d^2$ by the same order: the covariance $\mathbb E_z A_1$ replaces $a^2|z|^{-2}$. For $r\le2$ the difference is integrably bounded by $C(1+r^{-a}+r^{-2})$. For $r>2$, Taylor expansion on Gaussian increments of magnitude at most $r/2$ has centered linear term by symmetry and Hessian $Cr^{-4}$. At time $s\le1$, the complementary part costs at most $Ce^{-cr^2/s}(r^{-2}+s^{-1})$: split the Gaussian exponent into two halves and use $\sup_x\mathbb E_x|Z_{2s}|^{-2}\le C/s$, which follows by radial monotonicity or scaling and a split at $\sqrt s$. Integration in $s$ bounds the absolute error by $Cr^{-4}$. Rescale the first Gaussian on the same probability space to variance $\sigma_d^2>0$. The $W_2$ error is bounded by the higher-chaos standard deviation plus the change of the Gaussian standard deviation, proving the displayed rates at unit time.

The noise scales as $\dot F(t,x)\stackrel{\rm law}=\lambda^2\dot F(\lambda^2t,\lambda x)$, as is also immediate from its covariance. Under this scaling each deterministic ordered chaos kernel gives the same coupling parameter and the flat mass factor. Consequently the joint finite-dimensional ball laws satisfy
$
u_t(B_R)\ \stackrel{\rm law}=\ \lambda^d u_{t/\lambda^2}(B_{R/\lambda}).\tag{3}
$
For the CLT take $\lambda=\sqrt{t_R}$; for the other regimes take $\lambda=R$. No uniqueness is needed for this scaling.

## Strict positivity and extinction
Fix $q>0$. Smooth the noise in space by Gaussian convolution $S_\epsilon$, a strong contraction on the covariance Hilbert space (whose spatial Fourier density is proportional to $|\xi|^{2-d}$). The smoothed flat Wick Feynman–Kac mass $Y_\epsilon$ is nonnegative; its path exponential uses Brownian generator $\tfrac12\Delta$ and the deterministic Wick subtraction $\tfrac12 a^2q C_\epsilon(0)$, where $C_\epsilon$ is the smoothed covariance. Expanding the Wick exponential shows that each tested chaos kernel is the corresponding unsmoothed kernel acted on by $S_\epsilon^{\otimes n}$. The contraction, summable variances from (1), and strong convergence on each tensor power give $Y_\epsilon\to Y=u_q(B_1)$ in $L^2$.

For a smooth compact space-time Cameron–Martin shift $\phi$, the added deterministic potential $k_\phi(t,x)=\int |x-y|^{-2}\phi(t,y)\,dy$ is bounded; its smoothing does not increase that bound. The shifted smoothed masses are between $Y_\epsilon e^{-aq\|k_\phi\|_\infty}$ and $Y_\epsilon e^{aq\|k_\phi\|_\infty}$. Equivalence of shifted Gaussian measures gives the translated convergence in probability, so the sandwich passes a.s. along a subsequence. Therefore the event $Y=0$ is invariant modulo null sets under these shifts. Choose an orthonormal basis from a countable dense smooth linear span and restrict to the countable rational finite-coordinate shifts. Condition on the tail after coordinate $m$: invariance under rational translations in the first $m$ coordinates implies, using the positive Gaussian density and convolution with test functions, that the indicator is almost everywhere constant in these coordinates. It is hence tail-measurable for every $m$, of probability zero or one. The positive mean of $Y$ excludes one. The first chaos has positive variance, so $Y$ is nonconstant. This yields the positive, non-Gaussian middle law.

For extinction use two independent isonormal noises $F_1,F_2$, choose $0<a_0<a$, put $\gamma=a_0/a$, and drive the endpoint by $F=\gamma F_1+\sqrt{1-\gamma^2}F_2$. Projection onto the chaos of $F_1$ multiplies the $n$-th kernel by $\gamma^n$, so the conditional expectation of the endpoint mass given $F_1$ is the mass of the subcritical chaos at $a_0$. Both are nonnegative. Jensen for the concave function $x\mapsto\min(x,1)$ bounds its endpoint expectation by the corresponding subcritical expectation, which tends to zero by Mueller–Tribe [4], Theorem 2(ii). Thus $u_t(B_1)\to0$ in probability as $t\to\infty$. Scaling concludes the first theorem.

## A continuous-vague version and ball-path coupling
### Weak martingale on smooth tests
Let $P_t$ be the heat semigroup for $\tfrac12\Delta$. For real $f\in C_c^\infty(\mathbb R^d)$, write $I_n(t,f)$ for the ordered $n$-th chaos term, and write $J_n(t,f)$ for the same integral with terminal factor $P_{t-s_n}f$ replaced by $f$. The latter is a continuous $L^2$ martingale: viewed as an Itô integral at the last noise time, its integrand uses only earlier times. The ordered isometry at the final two spatial points $x,y$ gives
$
\begin{gathered}
\mathbb E|J_n(t,f)|^2
 =a^2\int_0^t ds\int_{\mathbb R^d}\!\!\int_{\mathbb R^d} f(x)f(y)|x-y|^{-2}\\
 {}\times \mathbb E_{x-y}\left[\frac{A_s^{n-1}}{(n-1)!}\right]dx\,dy .
\end{gathered}\tag{4}
$
Indeed the last pairing supplies $|x-y|^{-2}$, and the earlier pairings give the ordered inverse-square Brownian product with difference generator $\Delta$. The absolute sum of these second-moment integrals is finite by (1) and $a+2<d$. Orthogonality at terminal time and Doob's inequality give convergence of $\sum_{n\ge1}J_n(t,f)$ in $L^2$ of the uniform norm to a continuous martingale $J_t(f)$. The heat identity for $P_{t-s_n}f$ yields
$
u_t(f)=\int f+J_t(f)+\tfrac12\int_0^t u_s(\Delta f)\,ds.\tag{5}
$
In detail, expand the terminal factor as $f+\frac12\int_{s_n}^tP_{s-s_n}\Delta f\,ds$, and use Bochner Fubini in the deterministic kernel Hilbert space for each $n$. The second-moment bounds for $\Delta f$, uniform in $s\le T$, permit summation and time integration by orthogonality and dominated convergence. The deterministic term does not change because $\int\Delta f=0$. Formula (5) provides the continuous smooth-test modification.

For a countable rational linear dense family of these tests, with positive cutoffs for a compact exhaustion and nonnegative tests dense in the positive cone, positivity and linearity hold simultaneously at rational times by the smoothed Wick representation and its fixed-time $L^2$ limit. The estimate $|u_t(f)|\le\|f\|_\infty u_t(\chi)$, for a cutoff $\chi\ge1$ on the support, and positivity extend by continuity in time. Uniform test approximation then gives a positive Radon measure at each time and continuous vague paths. These agree at every deterministic time with the original chaos on bounded Borel compact tests: use compact test approximation and the locally integrable second-moment kernel, or equality of the first and second moment measures followed by bounded convergence. In particular a deterministic sphere has zero mass at each deterministic time, by the Lebesgue first moment. We do not use simultaneous zero boundary mass.

For $\phi\ge0$ smooth compact and deterministic terminal time $b$, projection on the noise up to $t$ and the heat semigroup give
$
\mathbb E[u_b(\phi)\mid\mathcal F_t]=u_t(P_{b-t}\phi)
 \qquad\text{at each deterministic }t\le b .\tag{6}
$
This is termwise restriction of all ordered noise times to $[0,t]$, with terminal heat factors composing. The noncompact heat test is allowed by cutoff approximation using its Gaussian tails and the bound (1). The conditional martingale has a continuous version in the Gaussian filtration, also obtained by the continuous ordered martingales of the projected chaos and Doob's inequality. On a full event the identity holds at all rational $t\le b$ and at $b$; for other times, positivity, vague continuity and uniform heat-test continuity on compact sets imply by Fatou the inequality with $u_t(P_{b-t}\phi)$ bounded above by this same continuous martingale. Only this inequality is needed below.

### Shell estimates and maximal replacement
For $R\ge10$, $0<h\le1$ and fixed $c$, write $S_{R,h}=\{x:||x|-R|\le ch\}$. One has $|S_{R,h}|\le CR^{d-1}h$, and for $x\in S_{R,h}$, $0<r\le4R$,
$
 |S_{R,h}\cap B(x,r)|\le C\min(r^d,h(r+h)^{d-1}).
$
The second bound follows by integrating over radii in the shell; the angular cap has aperture bounded by $C(r+h)/R$ by chord length, with a harmless bound by the entire sphere when this is large. For any test $|\phi|\le1$ supported there, the covariance in (2) therefore gives
$
\operatorname{Var}(R^{1-d}u_s(\phi))\le C_T h^2\ell_d(R)/R^2,\qquad
 0\le s\le T.\tag{7}
$
Here $\ell_d(R)=\log R$ for $d=3$, and $\ell_d(R)=1$ for $d\ge4$. To see the powers, for each $x$ use $r^d$ on $r\le h$, $Chr^{d-1}$ on $h\le r\le1$ with the local exponent $a<d-1$, and $Chr^{d-1}$ on $1\le r\le4R$ with $r^{-2}$. The integral per $x$ is at most $Ch\log R$ for $d=3$, $ChR^{d-3}$ otherwise. Multiplication by the shell volume and normalization gives (7). For the noise covariance alone the same argument uses exponent $2$ at small radii and requires replacing $\log R$ by $\log(R/h)$ when $d=3$, which is the same order at $h=R^{-1/2}$.

Partition $[0,T]$ into $O(1+T/h^2)$ intervals $[t_j,b_j]$ of length at most $h^2$. Take a nonnegative smooth $\phi\le1$ equal to one on the $2h$-widening of $S_{R,h}$, supported within a fixed multiple of $h$ from the sphere. For every $t\in[t_j,b_j]$, $P_{b_j-t}\phi\ge c_0\mathbf 1_{S_{R,h}}$, since the Gaussian displacement has probability bounded below to lie within $h$. By (6) and its common one-sided version, the normalized shell mass is bounded by a constant times the positive terminal martingale on each whole interval. The deterministic normalized mean is $O(h)$. Doob's inequality with (7), then a union bound over the intervals, yields
$
\mathbb P^*\!\left(\sup_{t\le T}R^{1-d}u_t(S_{R,h})>Ch+\lambda\right)
      \le \frac{C_T\ell_d(R)}{\lambda^2 R^2}\qquad(\lambda>0).\tag{8}
$
The right-hand probability bound comes from measurable martingale suprema, even if the raw ball supremum is not treated as measurable. The same bound, with adjusted $C$, controls the centered difference between ball and any smooth cutoff equal to the ball indicator off the shell.

### The explicit Brownian approximation
Now set $h=R^{-1/2}$ and choose a radial cutoff $\psi_R$ between zero and one with transition in the $h$-shell, with $|\Delta\psi_R|\le C h^{-2}$ there. The normalized integral drift in (5), which is centered since $\int\Delta\psi_R=0$, has squared $L^2$ supremum at most $C_T h^{-2}\ell_d(R)/R^2$ by (7) and Cauchy–Schwarz in time. Summing (4) over $n\ge2$ and using Doob gives squared normalized supremum at most
$
 C_T R^{2-d}\sup_{s\le T}
       \int_{|z|\le3R}|z|^{-2}(M_s(z)-1)\,dz .
$
This is $O(R^{-1})$, $O(R^{-2}\log R)$, or $O(R^{-2})$ in dimensions $3,4,\ge5$, respectively: the kernel is locally integrable and decays as $r^{-4}$. The first-chaos martingale is $a\int_0^t F(ds,\psi_R)$. Its normalized difference from $W_R$ has squared $L^2$ supremum $O(h^2\ell_d(R)/R^2)$ by the noise-only shell estimate. The normalizing variance of $W_R$ is exactly $\sigma_d^2$ by the spatial homogeneity of the covariance, and independent time increments make it Brownian. Combining these estimates with (8) proves the claimed rates. For arbitrary deterministic meshes, linear interpolation is a contraction of the uniform error at sample points; the Brownian modulus of continuity finishes the interpolation assertions. Finally the joint dilation of the deterministic kernels holds with the scaled noise, hence also with $W_R$. The continuous-vague measure version is determined by its countable rational-time smooth tests; its joint law with the scaled noise obeys the same dilation. Applying $\lambda=\sqrt{t_R}$ in (3) proves the effective-radius claim.

## References

1. [Dunlap, Hairer and Li, A critical stochastic heat equation with long-range noise](https://arxiv.org/abs/2509.23790).
2. [Kuzgun and Tao, Time-dependent averages of a critical long-range stochastic heat equation](https://arxiv.org/abs/2411.09058v2).
3. [Milesis and Li, Gaussian fluctuations of measurable observables of stochastic partial differential equations](https://arxiv.org/abs/2612.17288).
4. [Mueller and Tribe, A singular parabolic Anderson model](https://doi.org/10.1214/EJP.v9-189).
