# Existence and Uniqueness at the Mueller–Tribe Boundary and Nonexistence Beyond Hardy

Felix Dongting Fei · 17 December 2026

**Abstract.** For the stochastic heat equation with inverse-square spatial covariance, we establish the exact martingale bracket and uniqueness in the Mueller–Tribe moment class for deterministic initial measures at its energy boundary, including the Hardy coupling. At the critical coupling a logarithmic diagonal cutoff recovers the exact Gaussian-test second moments without an initial energy surplus. In a separate direction, we prove nonexistence above Hardy and for stronger locally integrable Riesz singularities in a local square-integrable test-martingale class. This direction uses a positive deterministic pair comparison, not an assumed singular Feynman–Kac representation.

## The two claims
Work in $d\ge3$ with kinetic generator $\tfrac12\Delta$ and white-time Gaussian noise, with spatial covariance $C(x-y)$. For $C(z)=|z|^{-2}$ and $0<\kappa\le\kappa_c=(d-2)/2$, set
$
 \alpha=\kappa_c-\sqrt{\kappa_c^2-\kappa^2}.
$
Write $H_\alpha$ for the deterministic nonnegative Radon measures $\mu$ for which there is $b>0$ with
$
 \iint(1+|x-y|^{-\alpha})\mu_b(dx)\mu_b(dy)<\infty,
 \qquad \mu_b(dx)=e^{-b|x|}\mu(dx).
$
Our Mueller–Tribe class keeps their moment assumptions (1.6), (1.7) in addition to the martingale problem (1.4), (1.5) [2], but uses deterministic initial data in $H_\alpha$ without an energy surplus. Precisely, an adapted nonnegative Radon process has continuous vague paths, and for $f\in C_c^2$,
$
\begin{gathered}
 M_t(f)=u_t(f)-\mu(f)-\tfrac12\int_0^t u_s(\Delta f)\,ds,\\
 d\langle M(f),M(g)\rangle_s=\kappa^2\iint f(x)g(y)C(x-y)u_s(dx)u_s(dy)\,ds .
 \end{gathered}\tag{1}
$
Here $M(f)$ is initially a local martingale. With $G_t$ the heat kernel for $\tfrac12\Delta$, the moment conditions for every nonnegative Borel $f$ are
$
\mathbb E u_t(f)=\int G_t(x-x') f(x')\,\mu(dx)\,dx',\tag{2}
$
$
\begin{gathered}
\mathbb E u_t(f)^2\le C_{d,\kappa}\int G_t(x-x')G_t(y-y')f(x')f(y')\\
 \times\left(1+\frac{t^\alpha}{|x-y|^\alpha |x'-y'|^\alpha}\right)
       \mu(dx)\mu(dy)\,dx'\,dy'.
\end{gathered}\tag{3}
$
Allow infinite right sides when the test is not integrable.

**Theorem 1.**
For $0<\kappa\le\kappa_c$, every deterministic $\mu\in H_\alpha$ has a solution in this class. Its law on continuous vague paths is unique, and it is the ordered Wiener-chaos solution.


Mueller–Tribe [2], Theorem 1 and Remark 3 prove the subcritical result with $H_{\alpha+}$; the same remark records the boundary chaos and its finite second moments, but leaves identification of its bracket and uniqueness open without the strict inequalities. Our new claim concerns precisely that bracket and uniqueness in their stated moment class, not a new chaos expansion or uniqueness from the local martingale problem alone.

**Theorem 2.**
Let either $C(z)=|z|^{-2}$ and $\kappa>\kappa_c$, or $C(z)=|z|^{-p}$ with $2<p<d$ and $\kappa>0$. For every nonzero deterministic nonnegative locally finite $\mu$ and $T>0$, there is no nonnegative adapted vaguely continuous solution of (1) on $[0,T]$ with square-integrable test martingales and
$
 \sup_{s\le T}\mathbb E[u_s(f)^2]<\infty
 \quad\hbox{for each }f\in C_c^\infty(\mathbb R^d).
$
It is enough instead to assume finite test second moments at each time and their local integrability in time, still with square-integrable test martingales.


No upper class conditions (2)–(3) are needed for Theorem 2. Mueller–Tribe [2], Section 2, Remark 1 suggested this finite-second-moment obstruction. Baras–Goldstein [1] is the classical deterministic inverse-square ancestor. The assertion is not a moment-free obstruction or a statement about limits of arbitrary noise regularizations.

## Near-diagonal mass from same-test moments
Let $\nu_s=\mathbb E[u_s^{\otimes2}]$, $c'=(x'+y')/2$, $z'=x'-y'$, and
$
 D_s(r)=\int_{|z'|\le r} e^{-2b|c'|}\nu_s(dx'\,dy'),\qquad 0<r\le1 .
$
Cover the near-diagonal set by products of enlarged cubes of side $O(r)$ from an $r$-grid; the pair products have bounded overlap and each lies in $|z'|\le Cr$. On such products $e^{-2b|c'|}$ is comparable to $e^{-b|x'|-b|y'|}$. Apply the same-test inequality (3) to the weighted indicator of each enlarged cube; no off-diagonal pointwise moment bound is assumed. The heat absorption $e^{-b|x'|}G_s(x-x')\le C_{b,T}e^{-b|x|}G_{2s}(x-x')$ and integration in the center coordinate then give
$
\begin{gathered}
D_s(r)\le C\iint\bigl[K_0(s,r,x-y)\\
 {}+s^\alpha|x-y|^{-\alpha}K_\alpha(s,r,x-y)\bigr]\mu_b(dx)\mu_b(dy),
\end{gathered}\tag{4}
$
Here $p_s$ is the heat kernel of $\Delta$, and
$
 K_m(s,r,z)=\int_{|z'|\le Cr}p_{Cs}(z-z')|z'|^{-m}\,dz'.
$
Fixed constants in the heat time and ball radius are harmless.

For $s\ge r^2$, a Gaussian bound on the ball gives
$
 K_m\le C r^{d-m}s^{-d/2}e^{-|z|^2/(Cs)} .
$ Absorb $|z|^\alpha$ into $Cs^{\alpha/2}$ after enlarging the Gaussian constant and use $r^\alpha\le s^{\alpha/2}$. Both terms in (4) are then bounded by $C r^{d-\alpha}s^{\alpha-d/2} I(s)$, where
$
 I(s)=\iint|x-y|^{-\alpha}e^{-|x-y|^2/(Cs)}\,\mu_b(dx)\mu_b(dy)\longrightarrow0 .
$
For $s\le r^2$, a Gaussian split gives
$
 K_m\le C s^{-m/2}\bigl(\mathbf 1_{\{|z|\le C'r\}}+e^{-|z|^2/(C'r^2)}\bigr).
$
Absorb the unweighted term by $r^\alpha|z|^{-\alpha}$ with a larger Gaussian constant, and use $s^{\alpha/2}\le r^\alpha$ for the weighted term. Thus $D_s(r)\le C r^\alpha J(r)$ for $s\le r^2$, where $J(r)\to0$ by dominated convergence against the finite weighted initial energy. The energy measure does not charge $z=0$.

If $2\alpha=d-2$, integration over time and logarithmic Cesàro averaging of $I(s)\to0$ yield
$
\int_0^T D_s(r)\,ds=r^{d-\alpha}o(\log(1/r)).\tag{5}
$
If $2\alpha<d-2$, let $\lambda=d/2-\alpha-1>0$. Splitting $\int_{r^2}^T s^{-1-\lambda}I(s)\,ds$ at a fixed small time and then sending that time to zero gives $o(r^{-2\lambda})$, so
$
\int_0^T D_s(r)\,ds=o(r^{\alpha+2}).\tag{6}
$
At each fixed $s>0$, $D_s(r)=O_s(r^{d-\alpha})$; in particular there is no diagonal mass. Summing the time-integrated bounds over dyadic relative shells after multiplying by $r^{-2}$ gives finite expected local Riesz energy in time. Also $\sup_{s\le T}\mathbb E[u_s(e^{-b|\cdot|})^2]<\infty$: apply the same heat absorption to $f=e^{-b|\cdot|}$, integrate the center, and use the supremum bound $C s^{-\alpha/2}$ for the relative heat convolution of $|z|^{-\alpha}$. The mass term is bounded, and the energy term is bounded by $C_T\iint |x-y|^{-\alpha}\mu_b(dx)\mu_b(dy)$.

## Exact second moments: center and relative coordinates
The bracket integrability just proved upgrades each local test martingale to square integrability on finite time intervals, and Doob and the drift estimate give $\mathbb E\sup_{s\le T}|u_s(f)|^2<\infty$ for compact tests. Product Itô and polarization yield
$
\partial_s\nu_s=\Bigl(\tfrac12(\Delta_x+\Delta_y)+\kappa^2|x-y|^{-2}\Bigr)\nu_s,
 \qquad \nu_0=\mu^{\otimes2},\tag{7}
$
as a weak measure equation. In product Itô, the expected stochastic integrals vanish by the $L^1$ maximal bound from BDG and Cauchy–Schwarz of the squared test suprema and expected brackets. Tensor tests extend to general compact smooth tests (including time-dependent ones) by approximating their derivatives on a common compact product support by finite tensor sums.

Fix a Gaussian translate $g_b(x)=e^{-|x-b|^2}$ (the subscript here indicates a center, not the weight parameter). In $c=(x+y)/2,z=x-y$, the pair operator is $\tfrac14\Delta_c+\Delta_z+\kappa^2|z|^{-2}$, and $g_b(x)g_b(y)=e^{-2|c-b|^2}e^{-|z|^2/2}$. Put $h(r)=r^{-\alpha}$, $r=|z|$, and $D=d-2\alpha\ge2$. Then $(\Delta_z+\kappa^2/r^2)h=0$ off zero. In annuli the bounded stopped transform by $h$ gives the radial generator $\partial_{rr}+(D-1)r^{-1}\partial_r$, the speed-$\Delta$ Bessel law of dimension $D$. The original and transformed radial motions do not hit zero from $r>0$ and do not explode, so exhaustion of annuli gives the backward test
$
\Phi_s(c,z)=A_{t-s}(c)\,h(r)w_{t-s}(r),\qquad
 w_v(r)=P^{\rm Bes(D)}_v(r^\alpha e^{-r^2/2}),\tag{8}
$
with $A_v$ the center heat evolution of $e^{-2|c-b|^2}$. It solves the backward equation off the diagonal. The annular transform and exhaustion identify $\Phi$ with the corresponding two-particle Feynman–Kac semigroup on this test, not with the moment of an arbitrary solution before the cutoff argument.

The estimates needed for $\Phi$ are uniform for $0\le v\le t$. The center Gaussian has Gaussian decay. For $D=2$, $w_v$ is the two-dimensional radial heat convolution of the globally $\theta$-Hölder function $r^\alpha e^{-r^2/2}$, $\theta=\min(\alpha,1)>0$. For $v\ge r^2$, cancellation of the heat derivative bounds $|w_v'(r)|\le C v^{(\theta-1)/2}\le Cr^{\theta-1}$ near zero. For $v<r^2$, convolve the initial gradient, using its $Cr^{\theta-1}$ bound within increments $r/2$ and the Gaussian factor $e^{-cr^2/v}$ times $C(1+v^{(\theta-1)/2})$ on the exceptional part. This again gives $|r w_v'(r)|\le Cr^\theta$. The functions and needed derivatives have Gaussian tails away from zero.

For $D>2$ it is enough that $w_v$ and $r w_v'$ are bounded uniformly near zero, with Gaussian tails at large radius. Couple radial flows using the same Brownian motion in the annuli. Their variational derivative in initial $r$ is $\exp(-(D-1)\int_0^v R_s^{-2}ds)\le1$; stop away from zero first and exhaust. The derivative of the terminal function is bounded by $C(1+r^{-p_0})e^{-c r^2}$, with $p_0=\max(1-\alpha,0)<1$. The Bessel Laplace law
$
 \mathbb E_r e^{-uR_v^2}=(1+4vu)^{-D/2}
                  \exp\!\left(-\frac{u r^2}{1+4vu}\right)
$
gives $\mathbb E_r R_v^{-p_0}\le C r^{-p_0}$. For $v\ge r^2$ use the Laplace prefactor in the Mellin integral, and for $v<r^2$ split the integral at $1/(4v)$, bounding the exponent below that split by $-ur^2/2$ and above it by $-r^2/(8v)$. With $2p_0<D$ the same estimate and Cauchy–Schwarz give Gaussian derivative tails, using the exponential Laplace moment. One can differentiate first for terminal functions with truncated bounded derivatives, then pass by local equicontinuity and smoothness off zero. This justifies the stated Bessel derivative bounds.

Apply (7) to $\Phi_s\eta(r)$, first with a smooth large-space cutoff. For fixed $\eta$ vanishing near zero, the exponential weighted moment bound and Gaussian decay allow removal of the space cutoff. The remaining error is
$
A h\left\{w\bigl(\eta''+(D-1)r^{-1}\eta'\bigr)+2w'\eta'\right\}.\tag{9}
$
For $D>2$, use a cutoff rising on $[\epsilon,2\epsilon]$, with first and second derivatives $O(\epsilon^{-1}),O(\epsilon^{-2})$. By (6) the integrated error tends to zero:
$
 C\epsilon^{-\alpha-2}\int_0^T D_s(2\epsilon)\,ds=o(1).
$ For $D=2$, let $L=\log(1/\epsilon)$, and $\eta=\chi(\log(r/\epsilon^2)/L)$ with $\chi=0$ below zero and $1$ above one. Then $|\eta''+r^{-1}\eta'|\le C/(r^2 L^2)$ and $|\eta'|\le C/(r L)$. On each dyadic transition shell the first drift error is $o(\log(1/r))/L^2$ by (5) and $d-2\alpha-2=0$. There are $O(L)$ shells with $\log(1/r)$ comparable to $L$, so the sum vanishes; the cross derivative has the additional $r^\theta/L$ in place of $L^{-2}$, also summable to $o(1)$. The terminal limit uses the absence of diagonal mass at fixed positive time. The initial limit is integrable by $H_\alpha$. It follows that for any solution in the moment class,
$
\mathbb E u_t(g_b)^2=\iint \Phi_0((x+y)/2,x-y)\,\mu(dx)\mu(dy).\tag{10}
$
This is the ordered chaos second moment by its two-path isometry and the same annular transform.

## Existence and identification with the noise
The boundary ordered chaos is the construction of [2], Section 3 and Remark 3. Its first moment is (2). The two-path isometry and the Brownian bridge bound [2], Lemma 3, valid up to the Hardy coupling, give (3): the normalized bridge of the difference divided by $\sqrt2$ uses that lemma with strength $\kappa^2/2$, and its power is $\alpha$. These bounds give the fixed-time $L^2$ series for compact bounded tests, and positivity of the tested mass follows by smoothing the noise in space: Gaussian convolution is a contractive Fourier multiplier on the Riesz covariance Hilbert space, converges strongly on each chaos tensor, and the smooth-noise Wick Feynman–Kac expectations against $\mu$ are nonnegative. In particular convergence in $L^2$ on each test follows from the summable chaos variances and contraction.

To obtain the bracket rather than just the fixed-time chaos, replace the last heat-smoothed test in the $n$-th ordered integral by $f$, yielding a continuous martingale $J_n(t,f)$. The sum of its variances at $T$ is
$
 \kappa^2\int_0^T\iint f(x)f(y)|x-y|^{-2}
       \mathbb E[u_s(dx)u_s(dy)]\,ds
$
by the same ordered isometry at the last two spatial points; use nonnegative tests and Tonelli, then bound signed tests by their absolute values. It is finite by (5) or (6). Orthogonality and Doob give uniform-norm $L^2$ convergence of these martingales. Expanding the final heat factor as $f+\frac12\int P_v\Delta f\,dv$ and applying Bochner Fubini in the deterministic chaos kernels gives the weak drift $\frac12\int u_s(\Delta f)ds$; the uniform weighted second moment justifies the time integral after summation. Thus compact smooth test paths have simultaneous continuous modifications on a countable rational linear dense family. Positivity at rational times and the bound of $|u_t(f)|$ by the mass of a larger compact cutoff times $\|f\|_\infty$ extend to all times in that family by continuity. Uniform approximation of tests on each compact set yields positive Radon measures with continuous vague paths, including the deterministic initial value; the same fixed-time moment bounds extend to nonnegative Borel tests by the moment measures and monotone truncation.

Let $\mathcal H$ be the spatial Riesz covariance Hilbert space. A compactly supported signed measure of finite absolute Riesz energy embeds in $\mathcal H$ by Fourier energy and mollification. Thus $f u_s\in\mathcal H$ almost everywhere in $ds\,d\mathbb P$, and it is predictable, by weak tests against smooth bounded potentials on the support and separability. Testing its $\mathcal H$-valued chaos projections against smooth Hilbert directions gives the tested chaos for $u_s(f(C*\varphi))$; a countable dense set identifies the integrand. Adapted integration in the last noise time raises the chaos order by one and gives exactly $J_{n+1}$ for the $n$-th projection. The Itô isometry now identifies the sum as $\kappa\int f u_s\,dF_s$, so the bracket in (1) holds, not just the mean and the second-moment inequality. Initially this argument uses smooth compact $f$, and uniform $C^2$ compact approximation together with local energy and Doob extends it to $C_c^2$. This proves existence in Theorem 1.

For uniqueness, start with any solution in the specified class. It need not have been supplied with a driving noise. Take a countable dense compact-test family $f_i$ allowing common-support approximation, and set $q_i(s)=f_i u_s$ in $\mathcal H$. Divide the original martingales by $\kappa$; their predictable covariance rate is $\langle q_i,q_j\rangle_{\mathcal H}$. Apply predictable Gram–Schmidt to $q_i$, with a zero output on dependence. If $e_i=\sum_{j\le i} c_{ij}q_j$ is the new vector, integrate the same coefficient vector against the divided martingales to obtain $B_i$. Integrate truncated whole coefficient vectors first; their squared covariance norm is bounded by one, so the integrals converge by the martingale isometry even when individual $c_{ij}$ are unbounded. Then $d\langle B_i,B_j\rangle_s=\delta_{ij}\mathbf 1_{\{e_i\ne0\}}ds$. Let $P_s$ project onto the closed span of the $q_i$, and enlarge the probability space by an independent cylindrical Brownian motion $\bar F$ in $\mathcal H$. For $h\in\mathcal H$ form
$
 F_t(h)=\sum_i\int_0^t\langle h,e_i(s)\rangle\,dB_i(s)
             +\int_0^t\langle (I-P_s)h,d\bar F_s\rangle .
$
The series converges by square sums and the two terms supply complementary brackets; the joint covariance of $F(h),F(k)$ is $t\langle h,k\rangle$. The martingale characterization of Brownian motion gives a cylindrical Gaussian driver with the claimed time and spatial covariance, relative to the enlarged filtration. Rechecking brackets shows that each original divided martingale equals $\int q_i\,dF$; zero bracket of the difference suffices. Approximation gives this representation for all $C_c^2$ tests.

For a smooth compact deterministic Cameron–Martin direction $h$ on $[0,t]$, tilt by
$
 L_h=\exp\left(\int_0^t\langle h_s,dF_s\rangle-\tfrac12\int_0^t\|h_s\|^2\,ds\right).
$
Girsanov adds bounded deterministic potential $\kappa(C*h_s)$ to the weak drift; the potential is bounded by local integrability of $C$ and compact smoothness. The tilted martingale is true on this horizon: the original martingale supremum is $L^2$, the bounded-potential drift is controlled by compact mass, and Hölder with all moments of $L_h$ gives an $L^p$ maximal bound under the tilt for $1<p<2$. Tilted expectations have uniformly bounded exponentially weighted mass by Cauchy–Schwarz and the weighted second moment. The resulting deterministic linear heat equation with bounded potential is unique there, by the heat Duhamel formula and Gronwall in weighted total variation; the heat semigroup preserves the exponential weight up to a bounded factor on each finite time interval. Its solution is also the bounded-potential Feynman–Kac expectation. Pairing the ordered chaos with $L_h$ gives the same deterministic Duhamel expansion, by the Gaussian exponential identity for multiple integrals. As these exponentials for dense smooth directions span a total subset of the Gaussian $L^2$ space, the conditional projection of $u_t(g_b)$ onto $F_{\le t}$ is the chaos evaluation. Both have the same $L^2$ norm by (10). An orthogonal projection preserving the norm fixes the vector. Therefore the test masses agree almost surely.

Take rational times and Gaussian centers together. Each difference of the two measures has finite exponential weighted total variation at those times. If its Gaussian convolution vanishes on rational centers it vanishes everywhere by continuity; injectivity follows by the entire Laplace transform of the finite measure $e^{-|x|^2}\nu(dx)$, where $\nu$ is the signed difference. Successive one-variable analytic continuation from real arguments shows its Fourier transform vanishes. Thus the measures agree at rational times, and by vague continuity at all times. This proves the claimed path-law uniqueness, with no premise that the original filtration was Gaussian.

## A local second-moment obstruction beyond the boundary
Assume a solution from Theorem 2 exists. Under the weaker time-integrated version, its test suprema still have finite second moments, by the deterministic drift Cauchy–Schwarz estimate and Doob for the square-integrable martingale. As in (7), product Itô gives
$
\partial_t\nu_t=L_0\nu_t+V\nu_t,\quad
 L_0=\tfrac12(\Delta_x+\Delta_y),\quad
 V=\kappa^2 C(x-y),\quad
 \nu_0=\mu^{\otimes2}.\tag{11}
$
For each compact product, tests nonnegative and equal to one on the compact show that $V\nu_t$ is locally integrable in time by the expected bracket, even interpreted as infinite on the diagonal before integration. The expected stochastic terms vanish by BDG and the preceding squared-supremum/expected-bracket estimates. Compact smooth tensors approximate general tests with their needed derivatives on a common support. Also $\nu_t$ is weakly continuous on compact tests by sample continuity, domination by squared compact mass suprema, and tensor approximation.

Fix a bounded connected smooth domain $\Omega$ in pair space containing a compact positive $\mu^{\otimes2}$-mass set, a compact part where one final test $f\otimes f$ is positive, and a small ball around a diagonal point. Put $W_N=\min(V,N)$, continuously defined at collision. It is bounded and Lipschitz for fixed $N$, and
$
\nu_t\big|_\Omega\ \ge e^{t(L_0^\Omega+W_N)}(\mu^{\otimes2})\big|_\Omega,\tag{12}
$
where $L_0^\Omega$ is the Dirichlet generator and the right-hand initial measure is restricted to $\Omega$. For the comparison, spatially mollify $\nu_t$ using a nonnegative compactly supported kernel of width $\delta$ in full pair space. The mollified measure densities are locally absolutely continuous in time by (11) and satisfy $\partial_t\nu^\delta-L_0\nu^\delta\ge(W_N-\operatorname{Lip}(W_N)\delta)\nu^\delta$. Compare to the zero-boundary solution on $\Omega$ with nonnegative compactly cut-off initial mollified data below $\nu^\delta_0$. The boundary trace of the difference is nonnegative; negative-part energy and Gronwall preserve the inequality. Pair with compact tests and pass $\delta\downarrow0$ at fixed $N$ and fixed initial cutoff, using continuity of the bounded-potential Dirichlet semigroup on the compact cutoff support. Then increase the cutoff to one. This yields (12) without defining an unbounded-potential semigroup for the solution.

In orthonormal pair coordinates $Z=(x+y)/\sqrt2$, $r=(x-y)/\sqrt2$, the kinetic operator is $(\Delta_Z+\Delta_r)/2$, and for $p=2$ the potential is $\kappa^2/(2|r|^2)$. Choose normalized nonnegative annular $h\in C_c^\infty(\mathbb R^d)$ with
$\kappa^2\int |r|^{-2} h^2>\int|\nabla h|^2$, using the sharp Hardy inequality and its logarithmically cut-off minimizing tests. For $p>2$ any nonzero such $h$ works after rescaling. With a normalized nonnegative smooth center bump $g(Z)$, use
$
 F_\epsilon(Z,r)=g(Z)\epsilon^{-d/2}h(r/\epsilon).
$
Its support stays in one compact $K\subset\Omega$ for small $\epsilon$. Choose $N_\epsilon$ larger than the potential on its support. Its expectation of $L_0^\Omega+W_{N_\epsilon}$ is at least $c\epsilon^{-2}$, since the relative kinetic and potential scale respectively as $\epsilon^{-2}$ and $\epsilon^{-p}$, with strict positivity of the coefficient at $p=2$. Spectral Jensen for the unit vector $F_\epsilon$ gives
$
 \big\langle F_\epsilon,e^{(t/3)(L_0^\Omega+W_{N_\epsilon})}F_\epsilon\big\rangle
 \ge e^{ct/(3\epsilon^2)}.
$
The first and last thirds of the same bounded-potential semigroup dominate the killed free heat semigroup, since $W_{N_\epsilon}\ge0$. Evolving the compact positive initial measure and final test by this killed heat kernel yields functions bounded below on $K$ by positive constants independent of $\epsilon$, by positivity and compactness in connected $\Omega$. Each therefore dominates a constant times $\epsilon^{d/2}F_\epsilon$. The full semigroup pairing in (12) is bounded below by $c\epsilon^d e^{ct/(3\epsilon^2)}$, which diverges for every fixed $t>0$. This contradicts the finite second moment of $u_t(f)$, proving Theorem 2.

## References

1. [Baras and Goldstein, The heat equation with a singular potential](https://doi.org/10.1090/S0002-9947-1984-0742415-3).
2. [Mueller and Tribe, A singular parabolic Anderson model](https://doi.org/10.1214/EJP.v9-189) ([preprint](https://arxiv.org/abs/math/0204089)).
