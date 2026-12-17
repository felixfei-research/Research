# The Semidisk Maximizes Peak Heat Flux on Convex Planar Domains

Felix Dongting Fei · 17 December 2026

**Abstract.** We prove the peak heat flux conjecture of Wang, Hoskins, Rachh and Barnett for the first Dirichlet eigenfunction of any bounded convex planar domain. The sharp constant is the semidisk value, and equality characterizes the semidisk up to similarities. A supporting line and a positive angular moment give a comparison with the normalized first eigenfunction of a semidisk, including at almost every boundary point of a nonsmooth convex domain.

## Statement
Let $\Omega\subset\mathbb R^2$ be bounded, open, nonempty and convex. Let $u>0$ be its first Dirichlet eigenfunction, normalized by $\int_\Omega u^2=1$, and write $k^2=\lambda_1(\Omega)$. Use the outward normal $\nu$, and let $g=-\partial_\nu u$ be the nonnegative Sobolev normal trace.
**Theorem.**
Let $j=j_{1,1}$ be the first positive zero of $J_1$. Then
$
 \frac{\|g\|_{L^\infty(\partial\Omega)}}{k^2}
 \le \frac{1}{\sqrt{\pi}\,j\,|J_0(j)|}.
$
Equality holds exactly for semidisks up to similarities. On a semidisk the peak occurs at the midpoint of its diameter.

This is Conjecture 3 and equation (3) of [2], whose authors identified the optimal value $0.365584022807\ldots$ from the semidisk. Their Theorem 2 proves a nonsharp universal bound, and their Theorem 4 proves stationarity under circular-arc variations. The comparison below yields the global sharp bound and its equality case without a smoothness assumption. The optimization concerns the normalized first eigenmode, not a heat problem with an arbitrary fixed initial profile.

## Zero extension and boundary blow-up
Convex-domain Dirichlet regularity gives $u\in H^2(\Omega)$ since $\Delta u=-k^2u\in L^2(\Omega)$. This is the standard convex-domain estimate [1], obtained from the Miranda–Talenti inequality on smooth convex approximants. With $U$ the extension by zero, the weak Green identity on the Lipschitz boundary gives

$$
(\Delta+k^2)U=g\,\mathcal H^1\!\restriction_{\partial\Omega}
 \quad\text{in distributions on }\mathbb R^2 .\tag{1}
$$

The sign can be seen in a local Lipschitz graph chart. For almost every inward vertical fiber the zero-trace nonnegative function has a one-dimensional $H^2$ representative with nonnegative derivative at its lower endpoint. The gradient's Sobolev trace has zero tangential component, by the zero Dirichlet trace, and its inward vertical component is a positive multiple of $g$. Thus $g\ge0$ almost everywhere.

The zero extension is globally Lipschitz. To see this, $u$ is bounded by standard elliptic estimates. At any interior point take a nearest boundary point and a perpendicular supporting line. The distance $z$ of the point to this line equals its distance to the boundary. In the entire domain $0\le z\le d$, where $d=\operatorname{diam}\Omega$, and the strip supersolution $k^2\|u\|_\infty z(d-z)/2$ bounds $u$ by the maximum principle. This gives $u(x)\le C\operatorname{dist}(x,\partial\Omega)$. The interior gradient estimate on balls of radius half that distance, applied to $-\Delta u=k^2 u$, bounds $\nabla u$ uniformly. Convexity then gives a Lipschitz representative inside; the distance bound preserves Lipschitz continuity under extension.

At almost every $p\in\partial\Omega$ the boundary graph is differentiable, $g$ has a surface Lebesgue value, and the tangent is a supporting line. Translate and rotate to $p=0$ with inward normal $e_2$, so $\Omega\subset\{y>0\}$. Write $U_\varepsilon(X)=U(\varepsilon X)/\varepsilon$. The Lipschitz estimate and $U(0)=0$ give local uniform subsequential convergence. In (1) the boundary measure under this scaling is $\varepsilon^{-1}(x\mapsto x/\varepsilon)_*(g\,d\mathcal H^1)$. It tends weakly locally to $g(0)\mathcal H^1\!\restriction_{\{y=0\}}$: graph differentiability at zero and the Lebesgue-point property of its slope give the tangent length measure, and the surface Lebesgue-point property of $g$ removes its variable part. The zeroth-order term is $\varepsilon^2 k^2 U_\varepsilon$ and vanishes locally. Thus every limit $U_*$ satisfies $\Delta U_*=g(0)\mathcal H^1\!\restriction_{\{y=0\}}$ and vanishes below the line. The difference $U_*-g(0)y_+$ is an entire distributional harmonic function, zero on the lower half-plane, hence zero. Consequently the entire blow-up converges locally uniformly to $g(0)y_+$ at each such $p$.

## Positive angular moment
Keep these coordinates and set
$
 A(r)=\int_0^\pi U(r\cos\theta,r\sin\theta)\sin\theta\,d\theta,
 \qquad J(r)=J_1(kr).
$
The function $A$ is locally Lipschitz. Using $\phi(r)\sin\theta$ on the upper half-plane, extended by zero, in the weak identity (1) for every nonnegative smooth $\phi$ compactly supported away from $0$, gives

$$
(rA')'+(k^2r-r^{-1})A\ge0
 \quad\text{as distributions on }(0,\infty).\tag{2}
$$

Indeed this test is Lipschitz and continuous, so smoothing converges both in $H^1$ and uniformly and is legitimate for the boundary measure. Integration in $\theta$ uses the zero boundary values of $U$ on the supporting line: $\int_0^\pi \partial_\theta U\cos\theta\,d\theta=\int_0^\pi U\sin\theta\,d\theta$. The source is nonnegative. The Bessel equation then gives on $0<r<j/k$
$
 W'=J\bigl[(rA')'+(k^2r-r^{-1})A\bigr]\ge0,
 \qquad W=r(JA'-J'A),
$
since $J>0$ there. Near zero $W=O(r^2)$ almost everywhere by Lipschitz continuity and $J(r)=O(r)$, so its nondecreasing representative is nonnegative. Thus $A/J$ is nondecreasing. The boundary blow-up and $J_1(kr)\sim kr/2$ yield

$$
A(r)\ge\frac{\pi g(0)}{k}J_1(kr)
 \qquad (0<r<j/k).\tag{3}
$$


## Sharp constant and equality
The normalized first eigenfunction $V$ of the semidisk $\{y>0,\ r<j/k\}$, extended by zero, has the positive separated form $J_1(kr)\sin\theta/M$ there, where
$
 M^2=\frac{\pi}{2}\int_0^{j/k}rJ_1(kr)^2\,dr
     =\frac{\pi j^2 J_0(j)^2}{4k^2}.
$
Here the integral follows from the standard Bessel norm identity at a Dirichlet zero (also obtained by differentiating the radial equation with respect to $k$ and integrating the boundary Wronskian), with $J_1'(j)=J_0(j)$. Positivity identifies the first mode. From (3) and Cauchy–Schwarz,
$
 1\ge \langle U,V\rangle
    =\frac{1}{M}\int_0^{j/k} rJ_1(kr)A(r)\,dr
    \ge \frac{2M g(0)}{k}
    =\frac{\sqrt\pi\,j|J_0(j)|}{k^2}\,g(0).
$
This holds at almost every boundary point in its corresponding supporting-line coordinates, proving the bound.

If the essential supremum equals the bound, choose a sequence of such boundary points whose flux approaches it. The boundary is compact, so the points and chosen inward normals have a convergent subsequence. The associated translated and rotated model eigenfunctions converge strongly in $L^2(\mathbb R^2)$, by continuity of rigid motions in $L^2$. Their inner products with $U$ tend to one by the last estimate. Equality in Cauchy–Schwarz makes $U$ the limiting model. Both are continuous and strictly positive exactly in their open domains, so $\Omega$ is that semidisk. Conversely the model has flux $k/(2M)$ at the midpoint of the straight side by the Bessel expansion at zero, and the flux is continuous along that side near the midpoint. Thus its essential supremum attains the bound in value. This does not require regularity at the two semidisk corners.

## References

1. [Grisvard, Elliptic Problems in Nonsmooth Domains](https://doi.org/10.1137/1.9781611972030).
2. [Wang, Hoskins, Rachh and Barnett, The peak heat flux conjecture for the first Dirichlet eigenmode of convex planar domains, v1](https://arxiv.org/abs/2603.16452v1).
