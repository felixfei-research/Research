# The quantum-dot Faber–Krahn inequality on simply connected domains

Felix Dongting Fei · 17 December 2026

## Abstract

For every positive parameter of the $\bar\partial$-Robin Laplacian on a bounded simply connected $C^2$ planar domain, the disk uniquely minimizes the first eigenvalue at fixed area. The equivalence of Duran, Mas, and Sanz-Perela then gives the strict Faber–Krahn inequality for all interior boundary parameters of their nonnegative-mass quantum-dot Dirac family on the same domain class. The proof continues nonvanishing in the scalar Robin parameter on a fixed domain, starting from the infinite-mass nonvanishing theorem of Ammari and Qiu. We use their existing sphere-map comparison, including its full latitude range.



## Statement and reduction
Let $\Omega\subset\mathbb R^2$ be bounded, simply connected, and have $C^2$ boundary, and let $D$ be a disk of area $|\Omega|$. With the convention of Duran, Mas, and Sanz-Perela [3], let $\mu_\Omega(a)$ be the first eigenvalue of the form
$$
 q_a[u]=4\|\partial_{\bar z} u\|_{L^2(\Omega)}^2
            +a\|u\|_{L^2(\partial\Omega)}^2,\qquad a>0,
$$
on their fixed graph form domain with $\partial_{\bar z} u\in L^2(\Omega)$ and $L^2$ boundary trace. Let $\lambda_\Omega(\theta;m)$ be the first nonnegative eigenvalue of their quantum-dot Dirac operator for mass $m$ and boundary angle $\theta$.

**Theorem.**
For all $a>0$, $\mu_\Omega(a)\ge\mu_D(a)$, with equality only for disks. Consequently
$\lambda_\Omega(\theta;m)\ge\lambda_D(\theta;m)$ for every $m\ge0$ and $-\pi/2<\theta<\pi/2$, again with equality only for disks.


This proves the simply connected part of Conjectures 1.1 and 1.3 of [3]. Their full domain class also includes multiply connected domains. Their equivalence theorem, asymptotic results near the zigzag parameters, and Duran's bounds for special geometric classes [2] are prior. The strict infinite-mass result for smooth simply connected domains is due to Ammari and Qiu [1]. In particular it is their nonvanishing theorem, rather than just their Faber–Krahn inequality, that is the starting point below. The new step here is continuation in the scalar $a$ on a fixed domain.

For a scalar eigenpair $(\mu,u)$, put $b=\mu/a>0$, and $v=-2i\partial_{\bar z} u/a$. The operator domain and boundary condition in [3, Sections 3.1–3.2] give $u,v\in H^1$ and the system
$$
 2\partial_{\bar z} u=iav,\qquad 2\partial_z v=ibu,\qquad
 v=i\nu u\quad\text{on }\partial\Omega,
 \tag{1}
$$
where $\nu$ is the complex outward unit normal. The corresponding massless differential expression is $D_0(u,v)^T=(bu,av)^T$. This is a two-coefficient first-order system; its use below does not require ordering the spectrum of an auxiliary massive Dirac operator. Indeed the effective mass $(a-b)/2$ need not be nonnegative.

We use standard boundary elliptic regularity for the massless MIT condition: on a smooth domain, the $W^{1,p}$ norm is bounded by the $L^p$ norms of $D_0(u,v)$ and $(u,v)$, $1<p<\infty$, with the corresponding higher order smooth-boundary estimates; see [1, Section 5.2] and the regularity result cited there. On the disk the first-order estimate also follows by flattening the boundary in conformal charts, reflecting the components using the MIT relation, and applying the interior Cauchy–Riemann estimate with a cutoff, as in the reflection used in [1, Section 4]. For normalized scalar bottom modes, $q_a[u]=\mu$ gives $\|v\|_2^2\le\mu/a^2$. Thus, on a fixed smooth domain with parameters and eigenvalues in compact positive intervals, ordinary elliptic bootstrapping gives smooth subsequential convergence. On the fixed disk with bounded coefficient weight multiplying $\operatorname{diag}(b,a)$ on the right, the same initial $H^1$ estimate, the planar $H^1$-to-$L^p$ embeddings, and the first-order estimate give uniform $W^{1,p}$ bounds for all finite $p$. No derivative of the weight enters this last argument.

## Nonvanishing along the scalar parameter
For the smooth-domain argument, let $S\subset(0,\infty)$ be the set of $a$ at which a first scalar eigenfunction is nonvanishing on the closure. This is nonempty. In fact, take the first positive massless infinite-mass Dirac eigenvalue $\ell$ on $\Omega$. Its upper component is nonvanishing up to the boundary, by the proof of [1, Theorem 5.4]. At $a=\ell$, [3, Proposition 3.2] identifies its scalar eigenvalue $\ell^2$ as the scalar bottom.

We record the identities which make the continuation work even if $b>a$. The real stream $p$ of [1, Proposition 3.1] is defined by
$$
 \partial_{\bar z} p=\tfrac i2\overline u v,\qquad p|_{\partial\Omega}=0.
 \tag{2}
$$
The integrability and constant boundary trace follow directly from (1) and simple connectivity; differentiating gives
$\Delta p=a|v|^2-b|u|^2$ and $|\nabla p|^2=|u|^2|v|^2$. If $u$ does not vanish on the closure, $p>0$ in the interior: at an interior critical point $v=0$ and $\Delta p<0$, excluding a minimum. For $W=|u|^2-ap$ the corresponding identity is
$$
 \partial_{\bar z} W=u\,\overline{\partial_z u},\qquad
 \Delta W=4|\partial_z u|^2-ab|u|^2.
$$
The same minimum test gives $W\ge\min_{\partial\Omega}|u|^2>0$. The calculation uses only $a,b>0$.

For any $\xi\in H^1(\Omega)$, at such a nonvanishing solution the scalar ground-state identity is
$$
 q_a[u\xi]-\mu\|u\xi\|_2^2
 =4\int_\Omega\bigl(W|\partial_{\bar z}\xi|^2+ap|\partial_z\xi|^2\bigr).
 \tag{3}
$$
To see the sign structure, expand $\partial_{\bar z}(u\xi)$, subtract the weak scalar equation tested against $u|\xi|^2$, and use $(\partial_{\bar z} u)\overline u=a\,\partial_{\bar z} p$. The remaining cross term divided by four is
$$
 a\operatorname{Re}\int_\Omega
          \partial_{\bar z} p\,(\xi\partial_z\bar\xi-\bar\xi\partial_z\xi)
 =a\int_\Omega p\bigl(|\partial_z\xi|^2-|\partial_{\bar z}\xi|^2\bigr).
$$
Here integration by parts uses $p=0$ on the boundary. Smooth test functions followed by density prove (3), the scalar version of [1, Lemma 3.2]. If the mode is the bottom, another normalized bottom eigenfunction can be divided by $u$ and tested in (3), which forces both Wirtinger derivatives of the quotient to vanish. Thus the bottom is simple.

The family $q_a$ is affine in $a$ on its common domain and has locally equivalent coercive graph norms. Its bottom varies continuously by min–max and a simple bottom continues locally by analytic form perturbation. The smooth spinor estimates above improve convergence of the locally continued normalized eigenfunction to uniform convergence. Since the initial one is bounded away from zero on the closure, $S$ is open.

For closedness let $a_j\to a>0$ in $S$, and pass to a subsequence of normalized bottom spinors and their streams. The limit solves (1) at $b=\mu_\Omega(a)/a$, and the limiting stream is nonnegative. We use the boundary calculation of [1, Lemma 4.1, Sections 4.2–4.3], with the following coefficient and regularity observations. In a conformal half-disk chart the half-spin pullbacks have matching trace on the real diameter. Reflect by swapping the components; the reflected equations interchange the positive coefficients times the conformal scale, but are still a system $\partial_{\bar z} F=C\overline F$ with $C$ bounded. Local Cauchy–Green factorization gives $F=QH$, with $Q$ invertible Hölder and $H$ holomorphic. One way to obtain it is to rewrite $C\overline F=B F$ by taking $B=C\overline F F^*/|F|^2$ off its zero set and zero on it; on a small disk the Cauchy–Green equation for $Q=I+T(BQ)$ is a contraction in the supremum norm, and $Q^{-1}F$ is holomorphic by the weak product rule. This also works for $W^{1,p}\cap C^\beta$ spinors with $p>2$: reflection creates no trace jump, and $Q$ is locally $W^{1,p}$ and Hölder. At an alleged boundary zero of a nontrivial spinor the factoring argument and matching give leading upper-half components $\alpha z^n$ and $\alpha\bar z^n$, for some $n\ge1$ and $\alpha\ne0$, with errors $O(|z|^{n+\beta})$. Indeed each leading coefficient must agree on the boundary, and if both vanished the common vector vanishing order would not have been minimal. Substitution in the pulled-back stream identity (2) then gives a nonzero multiple of $\operatorname{Im}(z^{2n+1})$ plus $O(|z|^{2n+1+\beta})$; the stream vanishes on the diameter. This expression changes sign in the upper half-disk, contradicting nonnegativity. In particular, no parameter ordering $a\ge b$ was used in excluding the boundary zero.

Because the boundary relation couples the two components, the limiting $u$ is nonzero on the boundary. Passing $W_j\ge\min_{\partial\Omega}|u_j|^2$ to the limit and using $p\ge0$ gives nonvanishing throughout. Hence $S$ is closed, so $S=(0,\infty)$.

## Comparison with the disk
For the nonvanishing bottom spinor let $k=\sqrt{ab}=\sqrt{\mu_\Omega(a)}$, and set
$$
 \eta=\frac{\sqrt a\,v}{\sqrt b\,\overline u},\qquad
 N=\frac{(2\operatorname{Re}\eta,\,2\operatorname{Im}\eta,\,1-|\eta|^2)}
           {1+|\eta|^2}.
$$
The calculation of [1, Sections 6.1–6.3] applies verbatim to (1): $|\nabla N|^2+2J_N=4k^2$, with $J_N$ the signed spherical Jacobian in their convention. On the boundary $|\eta|=\sqrt{a/b}$, so $N_3=c=(b-a)/(b+a)$. The azimuth winds once: the MIT relation gives the winding of the outward normal plus twice that of $u$, which is zero because $u$ is nonvanishing on the closed simply connected domain. Thus the degree is one for points above the boundary latitude.

The geometric inequality of [1, Theorem 6.1] is already valid for every $-1<c<1$, including the part $c>0$ not generated by nonnegative mass in their spectral theorem. It gives $kR\ge x_c$ for $R=\sqrt{|\Omega|/\pi}$, where
$$
 \frac{J_1(x_c)}{J_0(x_c)}
 =\sqrt{\frac{1-c}{1+c}}=\frac ak,\qquad 0<x_c<j_{0,1}.
$$
Here $J_0,J_1$ are the Bessel functions and $j_{0,1}$ is the first positive zero of $J_0$. On the disk the strictly positive radial mode $J_0(k_D r)$ satisfies the scalar boundary law when
$$
 k_D \frac{J_1(k_D R)}{J_0(k_D R)}=a,\qquad 0<k_D R<j_{0,1}.
$$

This equation has a unique solution by the increasing quotient on that interval (see [1, Lemma 2.2]). The mode is the scalar bottom: (3) gives nonnegativity at that spectral parameter on $H^1$, and it suffices to test the actual bottom eigenfunction, which is in $H^1$. If $kR\ge j_{0,1}$, strict comparison with $k_D$ is immediate. Otherwise the inequality for $x_c$ gives $kJ_1(kR)/J_0(kR)\ge a$, hence $k\ge k_D$. Equality forces equality in the geometric comparison and therefore a disk.

## The $C^2$ case
Let $F:\mathbb D\to\Omega$ be a conformal map of the unit disk. By the Kellogg–Warschawski boundary regularity theorem, $F$ extends with $C^{1,\alpha}$ regularity for $\alpha<1$, and $|F'|$ is nonzero on the closed disk. Exhaust by the smooth domains $F(r\mathbb D)$, $r\uparrow1$. The scalar Rayleigh quotient for $F(r\mathbb D)$, pulled back by $F(rz)$, has invariant planar Dirichlet term $4\|\partial_{\bar z} u\|_2^2$, boundary weight $|rF'(rz)|$, and volume weight $|rF'(rz)|^2$. These positive weights converge uniformly and are bounded from zero. The bottom converges to that of $\Omega$ by min–max: the infimum may be taken over $H^1$ in each case because a minimizing eigenfunction belongs to $H^1$, and the maps are bi-Lipschitz on their closures. This avoids requiring a separate convergence theorem for the graph domains.

For a normalized ground spinor on $F(r\mathbb D)$, let $q_r$ be the coherent holomorphic square root of $rF'(rz)$. The half-spin pullbacks $\chi_1=q_r(u_r\circ F(r\,\cdot))$, $\chi_2=\bar q_r(v_r\circ F(r\,\cdot))$ satisfy the fixed disk MIT condition and the system
$$
 D_0\chi=|rF'(rz)|\,\operatorname{diag}(b_r,a)\chi,
 \qquad b_r=\mu_{F(r\mathbb D)}(a)/a .
$$
This follows by the chain rule including the holomorphic square root, as in [1, Section 5.1]. The fixed disk estimates give uniform $W^{1,p}$ bounds and a uniformly converging subsequence. Weighted normalization makes the limit nontrivial, and its inverse pullback is a scalar eigenfunction at the bottom by continuity of the quotient and the weak equation (1). It is smooth in the interior. The physical stream pulls back continuously with nonnegative sign and zero boundary value: the derivative equation is preserved by the same conformal factors, and the right sides converge uniformly with the spinors. If a boundary zero remained, flatten the *disk* boundary in a smooth chart and apply the bounded-coefficient reflection/factorization from the preceding section. This does not require second derivatives of $F$ up to the boundary. The half-spin factors are nonzero, so the resulting boundary nonvanishing transfers to $u$. The physical lower bound for $W$ passes to the limit by uniform convergence, leaving $u$ nonvanishing also in the interior.

The sphere map is continuous on the closure and real analytic in the interior. The continuation proof of [1, Theorem 6.1, Sections 7.1–7.5] requires only this weaker boundary regularity: apply all coarea, winding and Stokes calculations on the superlevel sets above regular latitudes $t>c$, whose closures are compactly contained in $\Omega$, and take $t\downarrow c$ in the area inequality. For the equality conclusion these nested superlevel sets are disks on regular levels, and their areas tend to $|\Omega|$ by the equality case of the same area comparison. Their radii tend to $R$; nested disks of radii converging to $R$ have centers converging by the nesting inequality. Their union is consequently a disk of area $|\Omega|$ contained in $\Omega$. Openness then forces $\Omega$ to be that disk. This gives the same strict scalar comparison on $C^2$ domains. Finally apply [3, Theorem 2.1(i)] at its prescribed scalar parameter for each $(\theta,m)$. If $\Omega$ is not a disk, the scalar strict inequality holds at that parameter, so it yields the strict Dirac inequality. No assertion is made at the endpoint zigzag operators or for negative physical mass.

## References

1. H. Ammari and J. Qiu, On the Dirac Faber–Krahn Conjecture, [arXiv:2610.08665v2](https://arxiv.org/abs/2610.08665v2).

2. J. Duran, Eigenvalue bounds for quantum dot Dirac operators, *Complex Anal. Oper. Theory* **20** (2026), 210. [doi:10.1007/s11785-026-02074-5](https://doi.org/10.1007/s11785-026-02074-5).

3. J. Duran, A. Mas, and T. Sanz-Perela, A connection between quantum dot Dirac operators and $\bar\partial$-Robin Laplacians in the context of shape optimization problems, *J. Funct. Anal.* (2026), 111398. [arXiv:2507.18698v2](https://arxiv.org/abs/2507.18698v2).
