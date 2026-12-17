# Circumradius and Dirichlet eigenfunctions for the largest-Hessian operator

Felix Dongting Fei · 17 December 2026

## Abstract

The generalized principal eigenvalue of the negative largest Hessian eigenvalue on a bounded convex domain of circumradius $R$ equals $\pi^2/(4R^2)$. The upper bound follows from the restrictions of a positive viscosity supersolution to the balanced contact rays of an inner circumball. At fixed diameter the minimizing domains are precisely those whose closures contain a regular simplex of the same diameter; in the plane this includes the Reuleaux triangle. At fixed planar perimeter $P$, the infimum $4\pi^2/P^2$ is not attained. These conclusions answer the three minimization conjectures of Parini, Rossi, and Salort. A positive continuous zero-trace eigenfunction exists at the critical value exactly when the enclosing-ball center is interior.



## The circumradius formula
For a nonempty bounded open convex set $\Omega\subset\mathbb R^N$, let $R(\Omega)$ be the radius of the smallest closed Euclidean ball containing $\overline\Omega$. Write $\lambda_{\max}(A)$ for the largest eigenvalue of a real symmetric matrix. We use exactly the positive-supersolution definition (1) of Parini, Rossi, and Salort [3]: $\mu_1(\Omega)$ is the supremum of all $\mu$ for which
$$
 -\lambda_{\max}(D^2u)\ge \mu u\qquad\text{in }\Omega
$$
has a finite positive lower semicontinuous viscosity supersolution. The definition imposes no boundary condition on $u$. We treat existence of a continuous Dirichlet eigenfunction separately in Theorem 2.

**Theorem 1.**
Every nonempty bounded open convex $\Omega\subset\mathbb R^N$ satisfies
$$
 \mu_1(\Omega)=\frac{\pi^2}{4R(\Omega)^2}.
$$


The exact ball value was known, as were the rectangle values [1, 3]. Parini, Rossi, and Salort also obtain a diameter lower bound from Jung's theorem [3, (4)]. The missing estimate is the upper bound in terms of the same circumradius; the proof uses the directions at which the enclosing ball meets the convex set.

**Proof.**
Write $R=R(\Omega)$ and $c$ for a center of a smallest enclosing ball. Such a ball exists by compactness of $\overline\Omega$ and coercivity of the maximum distance as a function of the center. Let $k=\pi/(2R)$. Then $u(x)=\cos(k|x-c|)>0$ in $\Omega$. Away from $c$, the radial Hessian value is $-k^2u$; the tangential values are $-k\sin(k|x-c|)/|x-c|$, which are no larger because $\sin t\ge t\cos t$ for $0\le t\le\pi/2$. At $c$ the Hessian is $-k^2 I$, by the even Taylor expansion. Hence $\mu_1(\Omega)\ge k^2$.

For the reverse inequality we first record the contact geometry. For a compact convex body $K$, let its minimum enclosing ball have center $b$, radius $r$, and contact directions $e=(x-b)/r$ for $x\in K$ with $|x-b|=r$. Their convex hull contains zero. Otherwise a separating vector $v$ has $v\cdot e$ uniformly positive for all contacts. By compactness this positivity also holds for all sufficiently near-contact points, in the form $v\cdot(x-b)\ge\delta>0$. Moving $b$ to $b+hv$ decreases their squared distances by at least $2h\delta-h^2|v|^2$; the remaining points have a uniform strict radial gap. For sufficiently small $h>0$ all distances would be strictly less than $r$, a contradiction. By Carathéodory's theorem there are distinct contact directions $e_1,\ldots,e_m$, $m\le N+1$, and weights $a_i>0$ satisfying
$$
 \sum_i a_i=1,\qquad \sum_i a_ie_i=0.
$$
In particular $b=\sum_i a_i(b+re_i)\in K$.

Suppose that an admissible supersolution exists at $\mu=\kappa^2>\pi^2/(4R^2)$. We show that its restriction $v(t)=u(x+te)$ to any interior segment in a unit direction $e$ satisfies $v''+\kappa^2 v\le0$ in distributions. Let $\phi$ touch $v$ from below at $t_0$; subtract $(t-t_0)^4$ to make the contact strict. In transverse coordinates $y$ minimize $u(t,y)-\phi(t)+M|y|^2$ on a small closed cylinder contained in $\Omega$, with axis $y=0$ and $t_0$ interior. The minimum exists by lower semicontinuity. Comparing with the value at $(t_0,0)$ and using positivity bounds $M|y|^2$. Every subsequential limit lies on the axis, and lower semicontinuity and strict contact force its $t$-coordinate to be $t_0$. The comparison also shows $\limsup u(t_M,y_M)\le u(t_0,0)$; the reverse lower bound is lower semicontinuity. Thus for large $M$ we have an interior lower test with axial curvature $\phi''(t_M)$. Since the largest Hessian eigenvalue is at least its axial quadratic form, the supersolution inequality gives $\phi''(t_0)+\kappa^2 v(t_0)\le0$ in the limit.

In particular all lower tests of $v$ have nonpositive curvature. A finite lower semicontinuous function with this property is concave: if it lies strictly below a chord at an inner point, subtract from the chord a sufficiently small positive multiple of $(t-a)(b-t)$ on the chord interval $[a,b]$. The resulting strictly convex parabola lies strictly above the function at that point. Shift it down by the attained negative interior minimum of function minus parabola to obtain a lower test, a contradiction. The restriction $v$ is consequently continuous. Let $p$ be a twice continuously differentiable primitive with $p''=\kappa^2v$. Every lower test of $v+p$ has nonpositive curvature by the same viscosity inequality, so $v+p$ is concave and $v''+\kappa^2 v\le0$ distributionally. Since this applies on all lines, $u$ is a finite concave function on $\Omega$; it is locally Lipschitz and has a finite supergradient at each interior point.

Fix $z\in\Omega$ and set $K_\epsilon=z+(1-\epsilon)(\overline\Omega-z)$, $0<\epsilon<1$. Convexity and an interior ball at $z$ give $K_\epsilon\Subset\Omega$ and $R(K_\epsilon)=(1-\epsilon)R$. Choose $\epsilon$ small enough that $\kappa r>\pi/2$, where $r=R(K_\epsilon)$. At its enclosing center $b$ and balanced directions $e_i$, write $v_i(t)=u(b+te_i)$ on a neighborhood of $[0,r]$. The measures $d\sigma_i=-v_i''-\kappa^2v_i\,dt$ are nonnegative and locally finite. For $\pi/(2\kappa)<q<\min\{r,\pi/\kappa\}$, variation of constants gives
$$
 v_i(q)=v_i(0)\cos(\kappa q)
   +v_i'(0+)\frac{\sin(\kappa q)}{\kappa}
   -\int_{(0,q)}\frac{\sin(\kappa(q-t))}{\kappa}\,d\sigma_i(t).
$$
One can verify this by applying the distributional operator $d^2/dq^2+\kappa^2$ to the causal sine convolution and matching the value and right derivative at zero. The derivative uses the right limit so no atom at zero is included; the kernel vanishes at $q$. Since $v_i(q)>0$, the cosine is negative and the integral has nonnegative kernel, every $v_i'(0+)>0$. But a supergradient $g$ of $u$ at $b$ gives $v_i'(0+)\le g\cdot e_i$, and summing with weights $a_i$ yields $0<\sum_i a_iv_i'(0+)\le0$. This contradiction proves the upper bound.
□

## Diameter and perimeter minimization
**Corollary 1.**
For $N\ge2$ and diameter $D>0$, the minimum of $\mu_1$ over bounded open convex sets is
$$
 \frac{N+1}{2N}\frac{\pi^2}{D^2}.
$$
A domain attains it if and only if its closure contains the vertices of a regular $N$-simplex of side $D$. In the plane the Reuleaux triangle attains it, and it is the only minimizer of constant width up to congruence.

**Proof.**
Use the balanced contacts $x_i=c+Re_i$ for $\overline\Omega$. The weighted variance identity and Cauchy–Schwarz give
$$
 R^2=\sum_{i<j}a_i a_j|x_i-x_j|^2
 \le \frac{D^2}{2}\Bigl(1-\sum_i a_i^2\Bigr)
 \le \frac{D^2N}{2(N+1)}.
$$
Equality forces $m=N+1$, equal weights, and all mutual distances $D$. Conversely the vertices of such a simplex themselves have the displayed circumradius, so containing them forces equality. The interior of the simplex attains the minimum, and Theorem 1 yields the value.

The open Reuleaux triangle generated by an equilateral triangle of side $D$ has diameter $D$, as does every convex domain lying between the generating triangle and the Reuleaux triangle in the sense of closures. Conversely, any planar minimizer has such three vertices and, by the diameter constraint, lies in the three closed disks of radius $D$ centered on them. Their intersection is the Reuleaux triangle. If the smaller body has constant width $D$, its support-function deficit relative to that triangle is nonnegative and sums to zero in opposing directions. Thus it must vanish and the two bodies coincide.
□

**Corollary 2.**
Among planar bounded open convex sets with perimeter $P>0$, the infimum of $\mu_1$ is $4\pi^2/P^2$ and is not attained. Any sequence of rectangles of perimeter $P$ with one side tending to zero minimizes asymptotically.

**Proof.**
A planar enclosing circle has either two antipodal contacts or a triple with the center in their triangle. In the antipodal case the two boundary arcs between the contacts have total length strictly greater than $4R$: each is at least the length $2R$ of its chord, and equality for both would force an empty interior. In the triple case the positive angular gaps $\theta_i\le\pi$ add to $2\pi$. The perimeter of the inscribed contact triangle is $2R\sum_i\sin(\theta_i/2)>4R$, by $\sin s\ge2s/\pi$ on $[0,\pi/2]$ with strict inequality inside. Convex perimeter is monotone under inclusion, by the Cauchy width formula, so $P>4R$ in either case. Theorem 1 gives a strict lower bound $4\pi^2/P^2$. For the indicated rectangles $R\to P/4$, proving attainment of the infimum only in the limit. In fact after translations any subsequential Hausdorff limit of a minimizing sequence is a segment of length $P/2$: circumradius and perimeter (extended by the width formula to convex compact sets) are continuous, and a limit with interior would violate the strict inequality.
□

Corollaries 1 and 2 give Conjectures 4.1–4.3 of [3]. The planar Reuleaux minimizer is not unique in the unrestricted class.

## Positive critical Dirichlet eigenfunctions
The interior supersolution definition is distinct from the problem of obtaining a positive eigenfunction with continuous zero boundary data. For the largest-Hessian operator the latter problem also has a characterization in terms of the minimum enclosing ball.

**Theorem 2.**
Let $N\ge2$ and let $\Omega\subset\mathbb R^N$ be nonempty, bounded, open, and convex. Write $c$ for its enclosing-ball center and $k=\pi/(2R(\Omega))$. There is a positive viscosity solution $u\in C(\overline\Omega)$ of
$$
 -\lambda_{\max}(D^2u)=k^2 u\quad\text{in }\Omega,\qquad
 u=0\quad\text{on }\partial\Omega
$$
if and only if $c\in\Omega$. If $c\in\partial\Omega$, there is not even a positive critical supersolution with continuous zero trace at $c$.


Birindelli, Galise, and Ishii [2, Theorem 13] give the zero-trace eigenfunction on strictly convex domains. We use that theorem for inner approximants, not for $\Omega$ itself. The argument below settles the distinction between interior supersolutions and continuous zero-trace eigenfunctions, for this largest-index operator only.

**Proof.**
*Necessity.* Use balanced contacts $x_i$ and weights $a_i$ of $\overline\Omega$, so $\sum_i a_i x_i=c$ and $|x_i-c|=R$. Suppose $c\in\partial\Omega$. Fix $x\in\Omega$ sufficiently near $c$, put $\ell_i=|x_i-x|$, and use the ray towards $x_i$. The open chord, except possibly its far endpoint, lies in $\Omega$. All $\ell_i<\pi/k$ by taking $x$ near $c$. The one-dimensional inequality and positive sine kernel from Theorem 1 give
$$
 0<v_i(q)\le u(x)\cos(kq)+v_i'(0+)\sin(kq)/k
 \qquad (0<q<\ell_i).
$$
Rearrange and let $q\uparrow\ell_i$; no boundary value at $x_i$ is needed. If $g$ is any supergradient at $x$, it follows that
$$
 g\cdot(x_i-x)\ge \ell_i v_i'(0+)\ge u(x)F(\ell_i^2),
 \qquad F(s)=-k\sqrt{s}\cot(k\sqrt{s}).
$$
The function $F$ is strictly increasing and strictly convex near $R^2$. To see both signs, write $t=k\sqrt{s}$, $f(t)=-t\cot t$. At $t=\pi/2$, $f'=t$ and $f''=2$; hence $F'(R^2)=k^2/2$ and $F''(R^2)=k^4/(4t^2)>0$. Jensen's inequality gives
$$
 g\cdot(c-x)\ \ge\ u(x)F\bigl(R^2+|x-c|^2\bigr)>0,
$$
since $F(R^2)=0$ and the weighted second moment expands using $\sum_i a_i(x_i-c)=0$. Taking $x=c+t(y-c)$ with $y\in\Omega$, every supergradient satisfies $g\cdot(y-c)<0$ for all sufficiently small $t>0$. The supergradient inequality makes $u(c+t(y-c))$ strictly decreasing on that interval. Positivity contradicts zero continuous trace as $t\downarrow0$.

*Sufficiency.* Suppose $c\in\Omega$. Exhaust $\Omega$ by bounded strictly convex open sets $\Omega_j\Subset\Omega$. For example, if $p$ is the convex gauge of $\Omega-z$ with $z\in\Omega$, take the strict sublevel $p(x-z)^2+j^{-1}|x-z|^2<(1-j^{-1})^2$. These are nested and strictly convex, and every compact inner homothetic copy of $\overline\Omega$ is eventually included, so their closures converge in Hausdorff distance. By [2, Theorem 13] choose their positive continuous Dirichlet eigenfunctions $u_j$, normalized by $\max u_j=1$. Their eigenvalues are $\mu_1(\Omega_j)$: the largest-index operator with zero drift has exactly the positive supersolution definition used in Theorem 1. That theorem and continuity of the enclosing radius give $\mu_1(\Omega_j)\to k^2$.

Concavity, $0\le u_j\le1$, and interior compactness give uniform interior Lipschitz bounds and a locally uniform subsequential limit $u$; stability gives the viscosity equation. The limit is nonzero: a fixed interior point $z$ lies on the segment from any maximizing point of $u_j$ to a point in an eventually included fixed ball about $z$, on the opposite side. The weight of the maximizer can be bounded below uniformly using the radius of that ball and the diameter bound. Thus $u(z)>0$. Concavity and continuation of the segment from $z$ through any other interior point imply $u>0$ throughout $\Omega$.

Fix a boundary point $x_0$, choose a supporting plane through it, and take the inward normal coordinate $s\ge0$ with $s(c)=d>0$. For $0\le s\le\bar s<d/2$, the tangential coordinate $\xi$ measured from the projection of $c$ satisfies $|\xi|\le \bar r=\sqrt{R^2-(d-\bar s)^2}<R$. Choose $k<k'<\pi/(2\bar r)$, and let $w(\xi)=\cos(k'|\xi|)$; it is positive on that cap and $-D_\xi^2w/w\ge(k')^2 I$ as in the radial Hessian computation. Choose $0<\alpha,\beta<1$ with $(1-\alpha)(k')^2>k^2$. Decrease $s_0\le\bar s$ so that $\alpha\beta(1-\beta)/(2s_0)^2>k^2$. For $0<\delta<s_0$ use
$$
 b_\delta(s,\xi)=(s+\delta)^{\alpha\beta}w(\xi)^{1-\alpha}.
$$
Set $f=(s+\delta)^\beta$. Differentiating the product gives
$$
 -\frac{D^2 b_\delta}{b_\delta}
 =-\alpha\frac{D^2 f}{f}-(1-\alpha)\frac{D^2 w}{w}
    +\alpha(1-\alpha)(\nabla\log f-\nabla\log w)^{\otimes 2}.
$$
The first two terms are a block-diagonal form with the normal coefficient $\alpha\beta(1-\beta)/(s+\delta)^2$ and tangential form at least $(1-\alpha)(k')^2I$. Both bounds strictly exceed $k^2$, uniformly in $0\le s\le s_0$ and $0<\delta<s_0$. Hence $b_\delta$ is a strict supersolution for the eigenvalue of every sufficiently large $\Omega_j$.

On the closed $\Omega_j$ cap, $u_j/b_\delta=0$ on the true boundary and is uniformly bounded on $s=s_0$, since $u_j\le1$ and $b_\delta(s_0,\cdot)$ has a uniform positive lower bound. An interior maximum above this bound would give a smooth upper test by a positive multiple of $b_\delta$, contradicting the viscosity subsolution inequality. Thus $u_j\le C b_\delta$ in the cap. Let $\delta\downarrow0$, then $j\to\infty$; this gives $u(s,\xi)\le C s^{\alpha\beta}$ there. At each $x_0$ it follows that $u$ has continuous zero trace. This proves sufficiency.
□

The open half-disk has enclosing-ball center on its diameter edge and hence no positive continuous critical Dirichlet eigenfunction, despite its finite generalized principal eigenvalue. No simplicity or stronger regularity is asserted.

## References

1. I. Birindelli, G. Galise, and H. Ishii, Towards a reversed Faber–Krahn inequality for the truncated Laplacian, [arXiv:1803.07362](https://arxiv.org/abs/1803.07362).

2. I. Birindelli, G. Galise, and H. Ishii, Existence through convexity for the truncated Laplacians, *Math. Ann.* **379** (2021), 909–950. [arXiv:1902.08822](https://arxiv.org/abs/1902.08822).

3. E. Parini, J. D. Rossi, and A. Salort, Reverse Faber–Krahn inequality for a truncated Laplacian operator, *Publ. Mat.* **66** (2022), 441–455. [arXiv:2003.12107](https://arxiv.org/abs/2003.12107).
