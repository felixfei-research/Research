# The Robin Fundamental Gap on Convex Domains: a Planar Lower Bound and Higher-Dimensional Collapse

Felix Dongting Fei · 17 December 2026

**Abstract.** For bounded convex planar domains the Robin fundamental gap has a positive diameter-only lower bound uniform over all nonnegative Robin parameters. In dimensions three and higher its infimum at each fixed diameter and each fixed finite positive Robin parameter is zero, even over smooth strictly convex domains. A separate capsule limit disproves the same-parameter interval comparison already in dimension two. The planar proof uses a boundary-cancelling axial flux and does not identify the optimal constant.

## Statement and prior results
For a bounded convex open set $\Omega\subset\mathbb R^n$ and $\beta\ge0$, use the Robin form $Q_\beta[u]=\int_\Omega|\nabla u|^2+\beta\int_{\partial\Omega}|u|^2$ on $H^1(\Omega)$, and the Dirichlet convention at $\beta=\infty$. Write $\lambda_1,\lambda_2$ for the first two eigenvalues, counted with multiplicity.
**Theorem 1.**
There is an absolute $c>0$ such that every bounded convex planar domain of diameter $D$ and every $\beta\in[0,\infty]$ satisfy
$
 \lambda_2(\Omega;\beta)-\lambda_1(\Omega;\beta)\ge c/D^2.
$
For each $n\ge3$, $D>0$, and each fixed $0<\beta<\infty$, the infimum of this gap over smooth strictly convex domains of diameter $D$ is zero. It is approached along an explicit thin family, with gap $O(e^{-c_{n,D,\beta}/\sqrt\varepsilon})$ in its thickness parameter.

**Theorem 2.**
For every $n\ge2$, $D>0$, and fixed $0<\beta<\infty$, smooth strictly convex domains of diameter $D$ have gap strictly below that of the length-$D$ interval with parameter $\beta$.

The second theorem disproves Andrews–Clutterbuck–Hauer's interval comparison [2], already at zero potential, and Laugesen's Conjecture F [5]. Laugesen proves it for boxes; the ends of a thin capsule instead produce a smaller effective Robin parameter. The first theorem in $n\ge3$ also disproves the proposed monotonicity in the positive Robin parameter [7, 5]. This does not concern the classical diameter bounds at Neumann and Dirichlet endpoints [6, 1], the conditional log-concave-ground-state result of [2], or Kielty's negative-Robin collapse [4]. The large-positive planar area-normalized eigenvalue *ratio* upper bound of Gao–Wang–Zhu [3] addresses a different comparison. We do not identify the sharp planar infimum. Effective one-dimensional Robin spectral reduction and localization in thin curved tubes were established by [Bouchitté–Mascarenhas–Trabucho (2012), Eq. (1.2), Theorem 3.1 and Section 4](https://arxiv.org/html/1207.4492v1), with a lateral Robin coefficient scaled like inverse thickness, fixed cross-section and separately prescribed end coefficients. The present fixed homogeneous positive Robin conditions on convex domains yield a geometrically induced capsule end coefficient and the diameter-only gap dichotomy; there is no claim of novelty for thin-tube dimension reduction itself.

## Thin capsules and the interval comparison
Let $d=n-1$, let $\omega_j$ be the volume of the unit $j$-ball, and form the diameter-$D$ capsule from a strip of length $L_\varepsilon=D-2\varepsilon$ and radius $\varepsilon$ with two hemispherical caps. Write $\xi_\varepsilon=\lambda_1(B^d;\varepsilon\beta)$, $\mu_\varepsilon=\varepsilon^{-2}\xi_\varepsilon$. We prove for every fixed $k$ that

$$
\lambda_k(\Omega_\varepsilon;\beta)-\mu_\varepsilon\longrightarrow
 \lambda_k((-D/2,D/2);\beta_*),\qquad
 \beta_*=\frac{\beta\omega_n}{2\omega_d}.\tag{1}
$$

Use measure $\varepsilon^{-d}dx\,dy$ and shift the form by $\mu_\varepsilon$. In strip coordinates $t=y/\varepsilon$, the first transverse normalized mode $\phi_\varepsilon$ satisfies $\phi_\varepsilon=\omega_d^{-1/2}+O(\varepsilon)$ in $H^1$ and $\xi_\varepsilon=d\beta\varepsilon+O(\varepsilon^2)$. The mean-zero coercivity argument in the transverse estimate below gives both changes; the second transverse mode stays a uniformly positive distance away by Neumann comparison. Decompose the strip function as $f(x)\phi_\varepsilon(t)+w(x,t)$ orthogonally on each slice. The strip form controls $\|f'\|_2^2+\|w_x\|_2^2+c\varepsilon^{-2}\|w\|_2^2$.

On a unit half-ball $C$ with free hemisphere $\Sigma$ and flat seam $S=B^d$, let $U$ be the scaled cap function and $m$ its mean on $S$. Subtracting this mean gives
$\|U-m\|_{L^2(C)}+\|U-m\|_{L^2(\Sigma)}\le C_0\|\nabla U\|_2$
by Poincaré and trace. The shifted cap form is
$
 \varepsilon^{-1}\|\nabla U\|^2+\beta\!\int_\Sigma|U|^2
              -\varepsilon\mu_\varepsilon\!\int_C|U|^2.
$
Its constant part is $(\beta\omega_n/2+O(\varepsilon))|m|^2$, since
$|\Sigma|-d|C|=\omega_n/2$. The terms linear in $U-m$ are at most $C_1|m|\|\nabla U\|_2$ and the remaining ones at most $C_1\|\nabla U\|_2^2$. Young's inequality thus gives the lower bound $(\beta\omega_n/2-C_2\varepsilon)|m|^2+(2\varepsilon)^{-1}\|\nabla U\|_2^2$ for small $\varepsilon$. In a bounded shifted-form family the cap mass is $O(\varepsilon)$. Also the strip estimate implies $\|w(\mathrm{end})\|_2^2=O(\varepsilon)$ by the Hilbert-valued one-dimensional trace inequality, so the cap means equal $f(\mathrm{end})/\sqrt{\omega_d}+o(1)$ by matching seam traces.

For the upper min–max bound, pull any smooth interval-profile subspace back by the longitudinal dilation, use $f\phi_\varepsilon$ in the strip and $f(\mathrm{end})\phi_\varepsilon(t)$ in either cap. The seams match, cap kinetic cost is $O(\varepsilon)$ on the fixed subspace, and the masses and shifted forms converge to those in (1). For the lower bound, take the first $k$ orthonormal eigenfunctions along a subsequence attaining the lower limit. Their longitudinal profiles have bounded $H^1$ on the fixed interval after dilation, and compactness gives strong $L^2$ and endpoint convergence. They become orthonormal because the cap and remainder masses vanish. The lower cap and strip estimates give the interval form lower bound on each combination in the $k$-dimensional space, yielding the opposite min–max inequality.

Since $\omega_n/2=\int_{B^d}\sqrt{1-|t|^2}\,dt<\omega_d$, one has $0<\beta_*<\beta$. The interval gap is strictly increasing on the positive parameter range: scale to half-length $a=D/2$ and $\eta=\beta a$. The first roots $r_0\in(0,\pi/2)$ and $r_1\in(\pi/2,\pi)$ satisfy $r_0\tan r_0=\eta$ and $-r_1\cot r_1=\eta$, and in both cases
$
 \frac{d(r_i^2)}{d\eta}=\frac{2r_i^2}{r_i^2+\eta+\eta^2}.
$
This is strictly larger for $i=1$. The gap at $\beta=0$ follows by continuity. Thus (1) gives strict reversal for sufficiently thin capsules. For each such fixed capsule its smooth strictly convex support-function approximations (rotation convolution, then addition of a small ball) and diameter normalization have convergent Robin eigenvalues by the radial form-convergence argument in the final section. This preserves strict reversal.

## The uniform planar lower bound
By dilation take $D=1$, varying the dimensionless Robin parameter freely. Suppose gaps tend to zero along $\Omega_j,\beta_j$. Rotate and translate diameter endpoints to $(0,0),(1,0)$. Convex compactness gives a Hausdorff limit. If the limit has interior, the radial pullbacks and form convergence argument below for smoothing apply without change after choosing a common interior center. When $\beta_j$ tends to a finite parameter the limit is that Robin form. When $\beta_j\to\infty$, recovery uses transported Dirichlet test functions, while bounded energies and the uniformly nondegenerate boundary Jacobians force the traces to zero. Thus the limit is then Dirichlet. Either way the first eigenvalue of the connected limit is simple, contradicting vanishing gaps. Exact Neumann and Dirichlet parameters can be discarded by their classical bounds; assume henceforth $0<\beta_j<\infty$.

The remaining Hausdorff limit is the diameter segment. Write slices as $h_-(x)<y<h_+(x)$, $w(x)=h_+(x)-h_-(x)$, and $\varepsilon=\max w\to0$. Indices $j$ are occasionally suppressed. The width is concave, positive in $0<x<1$, and vanishes at both endpoints by the diameter property. The axis is in the closure, so $|h_\pm|\le\varepsilon$. The lower graph is convex and the upper one concave.

### The transverse estimate
The first Robin eigenvalue on a slice is $\mu_\beta(w)=w^{-2}a(\beta w)$, where $a(p)$ is the first eigenvalue on $(-1/2,1/2)$. Its normalized positive even mode is denoted by $\varphi_p$. The root equation $r\tan r=p/2$, $0\le r<\pi/2$, gives $a(p)=4r^2$, $a(p)\asymp\min(p,1)$, $a(p)=2p+O(p^2)$ at zero, and
$
 |\varphi_p(\pm1/2)|\le C/(1+p),\qquad
 p\|\partial_p\varphi_p\|_{C^1}\le C .
$
These follow by differentiating the root equation, using the variable $r^2$ near zero and $dr/dp=O(p^{-2})$ at infinity; the modes converge in $C^1$ to the normalized Dirichlet mode there. The min–max ground-energy formula makes $a$ nondecreasing and concave, so $0\le p a'(p)\le a(p)$ and

$$
1\le -w\mu_\beta'(w)/\mu_\beta(w)\le 2 .\tag{2}
$$

The first-to-second unit interval gap is at least $\pi^2$ by the root calculation in the capsule section. Surface coarea and $\beta\ge0$ bound the full form from below by axial kinetic energy, the slice ground potential $\mu_\beta(w)$, and the transverse excess, itself at least $\pi^2/w^2$ times the squared norm of the orthogonal slice remainder.

### Bounded transverse threshold
Let $\nu=\mu_\beta(\varepsilon)$. On a subsequence where it is bounded, the preceding estimates imply $\beta/\varepsilon$ bounded and $\beta\varepsilon\to0$; extract a limit $b=\lim\beta/\varepsilon$. Put $z=y/\varepsilon$, $H=w/\varepsilon$. There is an interior interval of uniformly positive length where $H\ge1/2$, by concavity along the longer side of a maximizer (use the central portion of that side). On its interior the scaled graphs have bounded slopes. Two disjoint axial bumps there, constant transversely, give $E_2\le C$, where $E_i=\lambda_i(\Omega_j;\beta_j)$: the bulk mass is comparable to $\varepsilon$, the axial cost is bounded relative to it, and the Robin quotient is $O(\beta/\varepsilon)$. For the normalized eigenfunctions in scaled measure, $U_i(x,z)=\sqrt\varepsilon\,u_i(x,\varepsilon z)$, the derivative bounds are $\|\partial_x U_i\|_2\le C$ and $\|\partial_z U_i\|_2\le C\varepsilon$ by positivity of the full form.

Here $H(x)\ge\min(x,1-x)$ by concavity and normalization. The scaled convex domains lie in a bounded box and have an inner disk of uniform positive radius: on a fixed interior interval with width bounded below, both scaled graphs have bounded slope. Their $H^1$ extension constants are uniform by radial bi-Lipschitz transports from disks, extendable radially to a larger common box. Weak $H^1$ and strong $L^2$ compactness for the extensions, together with almost-everywhere convergence of the convex-domain indicators, preserve the orthonormality of the zero-extended restrictions. Limits are longitudinal profiles $F_i(x)$, constant on slices of limiting width $H_*>0$ in the open interval. For tests $g(x)$ compactly supported there, the weak equation passes to
$
  -(H_*F_i')'+2bF_i=E_i^* H_* F_i .
$
In fact, on the support of the test the graphs converge uniformly, widths are bounded below, and straightening gives uniformly bounded $H^1$ norms on a fixed rectangle. Their bulk limits are strong, and the traces converge strongly by the compact trace embedding. Lateral surface factors are $1+O(\varepsilon^2)$ on that compact set. Axial terms converge by weak convergence on the limiting domain, using the strong indicators. The two $E_i^*$ agree. The flux argument below then forces proportionality, contradicting the retained orthonormality.

### Diverging transverse threshold
It remains to take $\nu\to\infty$. The function $V(x)=\mu_\beta(w(x))-\nu$ is convex and nonnegative. To see convexity, the inverse width-frequency relation is $w(k)=2\arctan(\beta/k)/k$. Both positive factors are decreasing and convex in $k>0$; their product is strictly decreasing and convex, so its inverse is convex decreasing. Squaring preserves convexity and composition with concave $w$ proves the assertion. The potential tends to infinity at either endpoint. Its sublevel length is continuous for positive levels, and increases from the length of its minimum set towards one. Choose $\ell\in(0,1)$ with $|\{V<\ell^{-2}\}|=\ell$, and $x_0$ its midpoint. Concavity of $w$ on the longer side of a maximizer and (2) give $V(x_m+t)\le C\nu|t|$ on that side for small $|t|$. Comparing with a one-sided interval of length $2\ell$ gives $\ell\ge c\nu^{-1/3}$. Since $\nu\le\pi^2/\varepsilon^2$, we have $\varepsilon/\ell\to0$ and $\ell^2\nu\to\infty$.

Use $s=(x-x_0)/\ell$, $z=y/\varepsilon$, $H=w/\varepsilon$, $Q=\ell^2 V$, with $Q=+\infty$ off the projected interval. Then $\{Q<1\}=(-1/2,1/2)$ and $Q\ge(|s|-1/2)_+$ by convexity and minimum zero. At each positive rational level extract convergent sublevel endpoints. Let $J$ be the union of interiors of the limiting intervals. It is connected and contains the open unit core. On compact subintervals of $J$, one larger sublevel bounds $Q$, giving local equicontinuity and local uniform convergence to a convex $Q_*$. Off $\overline J$, $Q\to\infty$ locally: a bounded sublevel point away from the closure together with the unit core would put it in a larger limiting sublevel interior. On compact subintervals of $J$, $H\to1$ and $H'\to0$ essentially uniformly by (2), since $|dH/dQ|\le(\ell^2\nu)^{-1}$. The two scaled graphs converge locally uniformly after extraction. They differ by one in the limit and are respectively concave and convex, so both are affine with the same finite slope $k$ on $J$, and their derivatives converge almost everywhere on each such compact interval.

Let $p_j=\beta_j\varepsilon_j\to p_*\in[0,\infty]$, passing to a subsequence; write $c_j$ for the scaled midline. The normalized slice mode in $z$ is
$
 \Phi_j(s,z)=H^{-1/2}\varphi_{p_jH}((z-c_j(s))/H).
$
On each compact inside $J$ it converges on matching slices to $\varphi_{p_*}(z-c_*(s))$, and its axial derivative converges boundedly almost everywhere to $-k\varphi_{p_*}'(z-c_*(s))$. The factor $p_j$ in differentiating the mode is controlled by $p\|\partial_p\varphi_p\|_{C^1}\le C$ and $H'\to0$.

Two disjoint smooth longitudinal bumps times $\Phi_j$, supported inside the middle half of the unit core, yield $E_2-\nu\le C\ell^{-2}$. Indeed the axial cost after scaling is bounded, the transverse shifted form is exactly $Q$, and the lateral coarea factor in scaled variables has surplus $O((\varepsilon/\ell)^2)$ on this core. Its coefficient in the scaled form is therefore $O(p_j)$, and multiplication by the squared mode trace $O((1+p_j)^{-2})$ gives a uniformly bounded contribution. With $U_i(s,z)=\sqrt{\ell\varepsilon}\,u_i(x,y)$ and $e_i=\ell^2(E_i-\nu)$, the lower form bound now gives
$
 0\le e_i\le C,\quad
 \|\partial_s U_i\|_2^2+\int Q|U_i|^2\le C,\qquad
 \|U_i-\Pi_jU_i\|_2^2\le C(\varepsilon/\ell)^2 ,
$
where $\Pi_j$ projects each slice onto its first mode and $w\le\varepsilon$ was used. The original positive form also gives
$\|\partial_z U_i\|_2^2+p_j\sum_\pm\|U_i(\cdot,z_\pm)\|_2^2\le C$, since $\varepsilon^2 E_2\le C$.

Each fixed slab $|s|<R$, $R\ge1$, of the scaled domains lies in a bounded box and contains a fixed-radius disk, by the unit core, the uniform $z$ bound and the interior slope bounds there. The uniform extensions used above therefore give local weak $H^1$/strong $L^2$, again also for zero-extended restrictions. The linear tail of $Q$ makes the restrictions uniformly tight globally; the divergent potential outside $\overline J$ forces zero limit mass there. The moving indicators have convex limits with measure-zero boundaries. Consequently the limiting functions retain orthonormality and, by the vanishing slice remainders, equal $F_i(s)\varphi_{p_*}(z-c_*(s))$ on $J$. The scalar $F_i$ are orthonormal in $L^2(J)$ and locally $H^1$. Local strong traces follow by straightening as above.

Test with $g(s)\Phi_j(s,z)$, with $g$ supported compactly in $J$. The transverse equation leaves $Q$, while in the axial term both derivatives include a tilt contribution and the cross integrals vanish since $\int\varphi_{p_*}\varphi_{p_*}'=0$. The excess lateral coefficient on each side is
$
 \frac{\beta_j\ell^2}{\varepsilon}
 \left(\sqrt{1+(\varepsilon/\ell)^2(z_\pm')^2}-1\right).
$
For finite $p_*$ this tends boundedly to $p_* k^2/2$; with the strong traces this gives the additional scalar term. For $p_*=\infty$ the coefficient is $O(p_j)$ locally, but the mode trace is $O((1+p_j)^{-1})$ and the eigenfunction trace is $O(p_j^{-1/2})$ in $L^2$; hence the excess vanishes. Thus

$$
-F_i''+(Q_*+K)F_i=e_i^*F_i,\qquad
 K=k^2\left(\|\varphi_{p_*}'\|_2^2+
      \frac{p_*}{2}\sum_\pm|\varphi_{p_*}(\pm1/2)|^2\right),\tag{3}
$$

with the boundary summand set to zero at infinity. The $e_i^*$ agree since $\ell\le1$ and the unscaled gap tends to zero.

### Boundary-cancelling flux
In the physical variables define $W(x)=\int_{h_-}^{h_+}(u_1\partial_xu_2-u_2\partial_xu_1)\,dy$, zero outside. Test each weak equation against the other eigenfunction times a smooth axial cutoff and subtract. The identical Robin boundary terms cancel, proving $W'=(E_1-E_2)\int_{h_-}^{h_+}u_1u_2\,dy$ on the entire line in distributions. Hence $|W|\le E_2-E_1$ by Cauchy–Schwarz and the zero exterior value. In the bounded-threshold variables the flux is $W$; strong and weak local convergence on moving slices gives the limit $H_*(F_1F_2'-F_2F_1')=0$. In the divergent case it is $\ell^2W$, with limit $F_1F_2'-F_2F_1'=0$ on $J$: the common mode drops out by normalization, and the two tilt terms cancel. The corresponding shared ODE on the connected interval has unique solutions for prescribed two-dimensional initial data (in divergence form use $F,H_*F'$). A zero Wronskian makes the two profiles proportional, contradicting orthonormality. No effective endpoint condition is needed. This excludes a gap-zero sequence and proves the absolute planar bound after restoring $D$.

## Exponential gap collapse in dimensions at least three
Write $d=n-1\ge2$, $I=(-D/2,D/2)$, $a_*=1/10$, and $a(x)=2a_*|x|/D$. Let $K_a\subset(-1,1)^d$ be cut by $|t_1+t_2|<2-a$ and $|t_1-t_2|<2-a$, with all remaining coordinates free in $(-1,1)$. Its planar base has area $4-2a^2$ and perimeter $8-4a(2-\sqrt2)$. Thus $p(a)=|\partial K_a|/|K_a|$ is the planar perimeter-to-area ratio plus $d-2$. Setting $q=2-\sqrt2$, the numerator of its derivative on $[0,a_*]$ is $-16q+32a-8qa^2<0$. The bodies
$
 \Omega_\varepsilon'=\{(x,y):x\in I,\ y/\varepsilon\in K_{a(x)}\}
$
are convex by the affine absolute-value inequalities, and reflection symmetric in $x$. Their diameters $D_\varepsilon$ lie between $D$ and $(D^2+4d\varepsilon^2)^{1/2}$. At the end set $s_\varepsilon=D/D_\varepsilon$: the Robin eigenvalues on $s_\varepsilon\Omega_\varepsilon'$ with parameter $\beta$ are $s_\varepsilon^{-2}$ times those on $\Omega_\varepsilon'$ with parameter $b=s_\varepsilon\beta$. We work uniformly in $b\in[\beta/2,2\beta]$.

For all $a\in[0,a_*]$, the optimal transverse Robin form bound is

$$
\varepsilon^{-2}\lambda_1(K_a;\varepsilon b)
       =\varepsilon^{-1} b\,p(a)+O(1).\tag{4}
$$

Indeed the domains $K_a$ have common inner and outer balls and uniformly Lipschitz radial identifications with the cube, so the trace and mean-zero Poincaré constants are uniform. A constant trial gives $\lambda_1(K_a;\varepsilon b)\le\varepsilon b p(a)$. Normalize its positive eigenfunction as $1+w$ with $w$ of mean zero. On the mean-zero space its shifted Robin form is uniformly coercive for small $\varepsilon$, with forcing functional $-\varepsilon b\int_{\partial K_a}v$. Hence $\|w\|_{H^1}\le C\varepsilon$, and testing the equation with $1$ proves (4).

On each lateral face, surface coarea in $x$ shows its boundary integral is at least the integral of the transverse surface integrals, since the tangential gradient of $x$ has norm at most one. The end faces cost nonnegative energy. Slicing and (4) consequently give the form inequality

$$
Q_b[u]\ge\int_{\Omega_\varepsilon'}
    \left(|u_x|^2+\bigl[\varepsilon^{-1}b\,p(a(x))-C\bigr]|u|^2\right).\tag{5}
$$

It holds on the full $H^1$ domain by density. On the other hand, use a transverse-constant smooth longitudinal bump supported in $(3D/8,7D/16)$. The transverse sides have area coarea factor $1+O(\varepsilon^2)$, since all nonvertical normals there come from affine faces of transverse slope $O(\varepsilon)$; the axial ends do not contribute. The relative longitudinal gradient cost is bounded. Therefore the ground energy $E_\varepsilon$ is at most $\varepsilon^{-1}b\,p(3a_*/4)+C$. The potential in brackets in (5) minus $E_\varepsilon$ is at least $c_0/\varepsilon$ on $|x|\le D/4$ and at least $-C_0/\varepsilon$ elsewhere, by strict decrease of $p$.

Let $\psi$ be the normalized positive ground state; simplicity on the connected domain gives evenness in $x$. With $g(x)=\kappa\varepsilon^{-1/2}(D/4-|x|)_+$ and $\kappa^2<c_0/2$, the eigenfunction identity
$
 Q_b[e^g\psi]-E_\varepsilon\|e^g\psi\|_2^2
  =\int_{\Omega_\varepsilon'}|g'|^2 e^{2g}\psi^2
$
follows by testing against $e^{2g}\psi$. Use (5), dropping its nonnegative axial term. Outside the barrier $g=0$; within the barrier the lower bound left after the right-hand term is at least $c_0/(2\varepsilon)$. It follows that $\int_{|x|\le D/4}e^{2g}\psi^2\le C$ and $\int_{|x|\le D/8}\psi^2\le C e^{-c/\sqrt\varepsilon}$. Choose a fixed smooth odd $\chi$ equal to $\operatorname{sgn}x$ outside $|x|<D/8$. The trial $\chi\psi$ is orthogonal to $\psi$, has norm squared $1-O(e^{-c/\sqrt\varepsilon})$, and its excess form energy is $\int|\chi'|^2\psi^2$ by the same identity with multiplicative weight $\chi$. The gap is positive by simplicity and at most $C e^{-c/\sqrt\varepsilon}$ by min–max. Dilation preserves the estimate.

For each fixed $\varepsilon$, write the polytope as the intersection of affine inequalities $\ell_j<0$ with $0$ strictly interior. The domains $\{\sum_j e^{p\ell_j}<1\}$ are bounded smooth strictly convex for sufficiently large $p$, with positive Hessian since the affine normals span, and converge in Hausdorff distance (sandwich by the offsets $\ell_j<-(\log J)/p$ for $J$ inequalities). The radial pullbacks to a common unit ball are uniformly bi-Lipschitz and the radial gauges and their almost-everywhere derivatives converge; for convex gauges this follows from local uniform convergence and one-sided difference quotients at their differentiability points. Thus the gradient matrices, mass densities and boundary densities converge almost everywhere and are uniformly bounded, with the gradient matrices uniformly coercive. Fixed test functions give the min–max upper convergence by dominated convergence. For weak $H^1$ sequences the gradient lower bound follows from duality against a fixed $L^2$ vector field followed by the supremum, using dominated convergence of the inverse matrices. The mass and Robin terms converge along such sequences by compact bulk and trace embeddings. This proves convergence of each fixed-index Robin eigenvalue, also allowing the parameter to vary continuously under diameter normalization. For each $\varepsilon$, take $p$ sufficiently large to preserve the exponential estimate, enlarging its constant if necessary.

Finally, on any member with gap at the prescribed $\beta>0$ below $\pi^2/D^2$, the Neumann gap is at least $\pi^2/D^2$ by Payne–Weinberger. Continuity in the Robin parameter on this fixed domain gives a strictly positive $\beta'<\beta$ with larger gap. This refutes Smits's monotonicity question in these dimensions.

## References

1. [B. Andrews and J. Clutterbuck, Proof of the fundamental gap conjecture, J. Amer. Math. Soc. 24 (2011), 899–916.](https://arxiv.org/abs/1006.1686)
2. [B. Andrews, J. Clutterbuck and D. Hauer, Non-concavity of the Robin ground state, Cambridge J. Math. 8 (2020), 243–310.](https://arxiv.org/abs/1711.02779v2)
3. [Y. Gao, K. Wang and A. Zhu, A Payne–Pólya–Weinberger inequality for Robin eigenvalues on convex planar domains, 2026.](https://arxiv.org/abs/2612.22316v1)
4. [D. Kielty, Degeneration of the spectral gap with negative Robin parameter.](https://doi.org/10.1002/mana.202200121)
5. [R. S. Laugesen, The Robin Laplacian: spectral conjectures, rectangular theorems.](https://arxiv.org/abs/1905.07658v1)
6. [L. E. Payne and H. F. Weinberger, An optimal Poincaré inequality for convex domains, Arch. Ration. Mech. Anal. 5 (1960), 286–292.](https://doi.org/10.1007/BF00252910)
7. [R. G. Smits, Spectral gaps and rates to equilibrium for diffusions in convex domains, Michigan Math. J. 43 (1996), 141–157.](https://doi.org/10.1307/mmj/1029005394)
