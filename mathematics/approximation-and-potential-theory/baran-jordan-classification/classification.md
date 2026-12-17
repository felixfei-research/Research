# Classification of Convex Baran Bodies by Euclidean Jordan Algebras

**Author:** Felix Dongting Fei  
**Date:** December 17, 2026  
[PDF](classification.pdf) · [LaTeX](classification.tex) · [Cite](citation.bib)

## 1. The theorem

Let \(K\subset\mathbb R^d,\ d\ge2\), be an arbitrary compact convex body with nonempty interior \(U\). Use total degree, the ordinary complexification \(\mathbb C^d\), the Siciak–Zaharjuta extremal function \(V_K\) with unit logarithmic growth normalization, and
\[
 \delta(x;v)=\lim_{t\downarrow0} V_K(x+itv)/t.
\]
On the same body, a **measurement** means any finite list of nonzero affine functions \(l_i\ge0\) on \(K\) with \(\sum l_i=1\). Use all such measurements, with no restriction on the effects. Define the maximum classical Fisher form
\[
 \mathcal F_x(v)=\sup_{(l_i)}\sum_i\frac{(Dl_i\,v)^2}{l_i(x)}.             \tag{1}
\]

**Theorem.** For every such body \(\mathcal F_x(v)=\delta(x;v)^2\), with a maximizing measurement. The following are equivalent:
1. At every \(x\in U\), the Baran norm is induced by an inner product.
2. At every \(x\in U\), (1) is a quadratic form in \(v\).
3. \(K\) is affinely isomorphic to the trace-one base of the square cone of a finite-dimensional Euclidean Jordan algebra.

No smoothness of the norm field or of the body, no strict convexity, homogeneity, symmetry or prior spectral decomposition is assumed. In case 3 the metric is real analytic; in Jordan trace coordinates it is
\[
 g_\rho(v,v)=\tau\big(v\circ L_\rho^{-1}v\big),\qquad L_\rho a=\rho\circ a.
                                                                            \tag{2}
\]
Here \(\tau\) is the spectral trace, not a representation-dependent matrix trace. Direct sums are allowed. A Euclidean Jordan algebra means a finite-dimensional real unital commutative algebra with Jordan identity \([L_a,L_{a^2}]=0\) and a positive definite inner product making all \(L_a\) self-adjoint.

**Consequence with the companion paper.** Among **all** full-dimensional compact convex bodies with pointwise inner-product Baran norm, the equilibrium orthogonal polynomials have a degree-compatible Laplace–Beltrami eigenbasis if and only if the body is an ellipsoid or a simplex. The same classification holds for the Einstein equation \({\mathrm{Ric}}=k g\) with constant \(k\). In fact the other bodies already fail preservation of affine functions and have unbounded unit Ricci curvature. This classifies the convex case of [P, Conjecture 1 and Question 1], not the nonconvex or relative algebraic cases. In particular in dimension two only ellipses and triangles occur: a Jordan algebra of dimension three has rank at most three; rank three leaves no off-diagonal spaces and rank two gives a ball base. Both negative tests in the companion paper apply in every dimension \(d\ge3\) to the solid circular cone over a \((d-1)\)-ball.

**References for the proof.** The classification uses the inscribed-ellipse theorem [BLMR] and standard Jordan facts [J]. The polynomial and Einstein consequences use the [companion analysis of Jordan state bodies](piazzon-counterexamples.md).

## 2. Fisher representation and contact witnesses

Homogenize the affine space: write \(V=\mathbb R^{d+1}\), \(u\) for the last coordinate functional, identify \(K\) with \(\{(x,1):x\in K\}\), let \(C\) be its closed positive cone, and put \(H=\ker u\). This cone is pointed with nonempty interior, and \(u\) is interior to \(C^*\). Affine measurements correspond exactly to
\[
 w_i\in C^*\setminus\{0\},\qquad \sum_i w_i=u .
\]
For \(p\in{\mathrm{int}}\,C,\ h\in V\), set
\[
 F_p(h)=\sup_{(w_i)}\sum_i\frac{w_i(h)^2}{w_i(p)} .
\]
All denominators are positive. At \(x\in U\) this restricts to (1) on \(H\).

By [BLMR, Theorem 4.1], for \(x\in U,\ v\in H\) we have \(\delta(x;v)\le1\) exactly when for some \(q\in K\)
\[
 E(\theta)=\cos^2(\theta/2)x+\sin\theta\,v+\sin^2(\theta/2)q\in K
 \quad\text{for all }\theta.                                              \tag{3}
\]
Indeed the reciprocal maximal inscribed-ellipse parameter gives the unit velocities; smaller ones follow by averaging with the reverse parameter. Segments are allowed, also by taking limits. With the half-angle substitution, (3) is equivalent to \(x+2t v+t^2q\in C\) for all real \(t\), equivalently
\[
 w(q)\ \ge\ w(v)^2/w(x)\qquad(0\ne w\in C^*),\qquad u(q)=1.               \tag{4}
\]
The inequalities themselves imply \(q\in C\). Summing over any measurement gives \(F_x(v)\le1\).

Suppose \(\delta(x;v)=1\), and take any feasible \(q\). Restrict (4) to the compact base \(w(x)=1\) of \(C^*\). The convex hull of the restrictions to \(H\) of the equality covectors contains zero. Otherwise a direction in \(H\) strictly positive on all such covectors gives a small perturbation of \(q\) making (4) uniformly strict by compactness, and hence allowing a larger multiple of \(v\). If no equality exists the same contradiction is immediate. Take a finite convex combination witnessing zero. The combined covector vanishes on \(H\) and equals one at \(x\), hence is \(u\). Absorbing the positive combination coefficients into the covectors yields a measurement \(w_i\) with equality in every term of (4). Consequently \(F_x(v)=1\). This proves (1) equals \(\delta^2\) by homogeneity, including attainment.

For \(p=a x,\ a=u(p)>0,\ h=s p+z,\ z\in H\), each measurement splits into radial and tangential terms and
\[
 F_p(h)=a s^2+\delta(x;z)^2/a .                                           \tag{5}
\]
The supremum is attained, and the pointwise inner-product hypothesis is equivalent to \(F_p(h)=G_p(h,h)\) for positive definite forms \(G_p\) throughout \({\mathrm{int}}\,C\). From now on assume it. In linear coordinates, identify \(G_p:V\to V^*\), \(A_p=G_p^{-1}:V^*\to V\); (5) gives
\[
 G_p p=u,\qquad A_p u=p,\qquad A_{a p}=a A_p\quad(a>0).                  \tag{6}
\]

## 3. Automatic regularity via quadratic curves

For fixed \(h\), \(F_p(h)\) is convex in \(p\), as a supremum of sums of reciprocals of positive affine functions with nonnegative coefficients. Thus the entries of \(G\) are locally Lipschitz by polarization, and differentiability points are dense by Rademacher. We show that in fact \(G\) is analytic. The argument also identifies a positive quadratic vector needed below.

At any \(p=a x\) and \(h=s p+z\) as in (5), put \(b=\delta(x;z)/a\). For \(b>0\) take (3) for \(v=z/(ab)\), with \(q\) and a contact measurement as above. Define
\[
 Q=s^2p+2s z+a b^2q,\qquad
 \gamma(t)=p+2t h+t^2Q.
\]
Then \(Q\in C\) by (3) in homogeneous form (substitute \(s\) and \(b\) as the two homogeneous parameters). For \(b=0\) take \(Q=s^2p\) and any measurement. In both cases the contact measurement attains \(F_p(h)\) and, writing \(p_i=w_i(p),\ r_i=w_i(h)/p_i\),
\[
 w_i(Q)=p_i r_i^2,\qquad w_i(\gamma(t))=p_i(1+t r_i)^2.                 \tag{7}
\]
For small \(t\),
\[
 \gamma(t)=a R(t) E(\theta(t)),\qquad
 R=(1+st)^2+b^2t^2,\qquad \theta=2\arctan\frac{bt}{1+st}.
\]
For \(b=0\) use the constant \(E=x\). Whenever the arc is interior, \(\delta(E;E')\le1\) by rephasing (3). Thus (5) gives
\[
 G_{\gamma(t)}(\gamma',\gamma')\le
 a\big((R')^2/R+R(\theta')^2\big)=4a(s^2+b^2)=4G_p(h,h).
\]
Conversely the map \(\Phi(y)=2(\sqrt{w_i(y)})_i\) has pullback form \(M_y=\sum_i w_i\otimes w_i/w_i(y)\le G_y\), and maps this short curve to a Euclidean straight segment of constant squared speed \(4G_p(h,h)\) by (7). So equality holds and the curve realizes the interior path distance from \(p\) for small \(t\): every competing path has length at least the Euclidean distance of the images.

At a differentiability point \(p\) differentiate \((G-M)_{\gamma(t)}\gamma'(t)=0\) at zero; this vector identity follows from equality of the speeds and positive semidefiniteness. The straight image gives
\[
 M_p\gamma''(0)+(D_{\gamma'(0)}M)_p\gamma'(0)
   =\tfrac12 d_y[M_y(\gamma'(0),\gamma'(0))]_{y=p}.
\]
Indeed differentiate \((D\Phi)^T(\Phi\circ\gamma)'\); the image acceleration vanishes. The scalar on the right has the same differential with \(G\) in place of \(M\), by the minimum of the nonnegative difference at \(p\). Substitution yields
\[
 G_p Q=d_y[G_y(h,h)]_{y=p}-2(D_hG)_p h.                                \tag{8}
\]
In particular \(Q=Q_p(h,h)\) is unique and quadratic in \(h\) there, with coefficients locally uniformly bounded at differentiability points by local Lipschitz continuity and positive definiteness.

We spell out the step from dense differentiability to analyticity. For differentiability centers \(p\) near any fixed \(p_0\in{\mathrm{int}}\,C\), the maps \(R_p(h)=p+2h+Q_p(h,h)\) admit analytic inverses on balls of a common positive radius around \(p\), taking values near zero, by the uniform quadratic bound (or contraction applied to \(h=(y-p-Q_p(h,h))/2\)). On a sufficiently small such neighborhood the calibration just proved applies all the way to \(t=1\): \(\gamma([0,1])\) stays interior by the uniform bounds, \(1+st>0\), and \(|r_i|\le c|h|\) uniformly since the dual bases \(w(p)=1\) are uniformly bounded near \(p_0\). Hence the squared path distance from \(p\) is the analytic function
\[
 D_p(y)=4G_p(R_p^{-1}(y),R_p^{-1}(y)),\quad
 dD_p(y)=2G_p(y-p,\cdot)+O(|y-p|^2)
\]
with uniform error. Its eikonal equation is
\[
 A_y(dD_p,dD_p)=4D_p(y).                                                  \tag{9}
\]
Away from \(p\) the differential of the distance has dual norm at most one by lengths of short straight segments and continuity, with equality along the calibrated curve. At \(p\) both sides vanish.

For \(N=\dim V\), choose \(N(N+1)/2\) vectors \(h_j\) such that the squares of \(G_{p_0}(h_j,\cdot)\) span the symmetric covariant matrices (a basis and pairwise sums suffice). Choose differentiability centers \(p_j=p_0-\epsilon h_j+O(\epsilon^2)\) by density. For one fixed sufficiently small \(\epsilon>0\), the squares of \(dD_{p_j}(p_0)\) span as well, by the uniform expansion. Thus (9) is an invertible analytic linear system for \(A_y\) near \(p_0\). This proves analyticity everywhere. In particular (8), the positive witness \(Q_p(h,h)\), and (7) are now available at **every** interior point.

## 4. A canonical choice of center and two squares

Maximize \(\det A_x\) on \(U\) in any fixed linear coordinate system on \(V\). The maximum is attained in \(U\). Indeed take one measurement spanning \(V^*\), possible by using small positive perturbations of positive multiples of \(u\) summing back to \(u\) (for instance scaled pairs \(u\pm\epsilon f_j\) for a basis \(f_j\)). Its effects have values at most one on \(K\), so \(G_x\) has a uniform positive lower bound. Thus \(A_x\) is uniformly bounded above. At a boundary point \(y\) take \(0\ne w\in C^*\) supporting there, \(w(y)=0\), scaled so \(u-w\) is positive and nonzero. The two-effect bound \(G_x\ge w\otimes w/w(x)\) gives \(A_x(w,w)\le w(x)\). Hence \(\det A_x\to0\) as \(x\to y\), proving the assertion by compactness.

Choose a maximizer \(p\). Use \(G_p\) as Euclidean inner product on \(V\) and identify duals by it. Thus
\[
 A_p=G_p=I,\qquad p=u,\qquad |u|=1,\qquad H=u^\perp .
\]
The determinant criterion is unchanged by the fixed change of coordinates. Write \(D_z A\) for the derivative at \(p\). Define a commutative bilinear product \(S\), and \(L_h k=S(h,k)\), by
\[
 \langle S(h,k),z\rangle=\langle h,(D_z A)k\rangle .
\]
Differentiating (6) gives \(S(u,h)=h\) and \(D_u A=I\). By (8) and differentiation of the inverse at \(p\),
\[
 Q(h):=Q_p(h,h)=2(D_h A)h-S(h,h)=2L_h^* h-S(h,h)\in C.                 \tag{10}
\]
For each \(h\), choose the attaining measurement in (7). At \(p\) its matrix \(M=\sum_i w_i\otimes w_i/p_i\) satisfies \(M\le I\) and \(Mh=h\). Since \(G_y(h,h)\ge M_y(h,h)\) with equality at \(p\), their derivatives agree. Therefore
\[
 h=\sum_i r_i w_i,\qquad
 S(h,h)=\sum_i r_i^2 w_i\in C^*,\qquad
 w_i(Q(h))=p_i r_i^2 .                                                   \tag{11}
\]
Here and below \(w_i\) is identified with its Euclidean vector in sums. The coefficient map \(a\mapsto\sum_i a_i w_i/\sqrt{p_i}\) has norm at most one because its product with its adjoint is \(M\). Taking \(a_i=\sqrt{p_i}r_i^2\) proves the key pointwise inequality
\[
 \|S(h,h)\|^2\le\sum_i p_i r_i^4=\langle S(h,h),Q(h)\rangle .             \tag{12}
\]

## 5. Gaussian cancellation at the determinant center

We prove \(Q(h)=S(h,h)\) identically. Let \(D(h)=Q(h)-S(h,h)=2(L_h^*h-L_hh)\); here \(D(h)\) denotes a vector, distinct from the derivative notation \(D_z A\). One has
\[
 \langle h,D(h)\rangle=0,\qquad D(h)\in H,\qquad D(h+s u)=D(h).
\]
The first is adjointness; the other two follow from \(S(u,h)=h,\ D_u A=I,\ (D_h A)u=h\). It suffices to work on \(H\). Write \(P\) for orthogonal projection onto \(H\) and take a standard Gaussian \(h\) there. Stationarity in each \(z\in H\) gives \(0=D_z\log\det A={\mathrm{Tr}}(D_z A)\). Consequently
\[
 \mathbb E\,P S(h,h)=0,                                                  \tag{13}
\]
because the Gaussian trace omits only the \(u\)-entry and \(S(u,u)=u\).

Let \(T(h)=\langle h,S(h,h)\rangle\). On \(H\) its gradient is
\[
 \nabla T=3P S(h,h)+D(h).
\]
The ordinary divergence \({\mathrm{div}}_H D\) is linear since \(D\) is homogeneous quadratic. Since \(h\cdot D(h)=0\), Gaussian integration by parts gives for every polynomial \(\phi\)
\[
 \mathbb E[D\cdot\nabla\phi]=-\mathbb E[\phi\,{\mathrm{div}}_H D].
\]
Testing the coordinate functions shows \({\mathrm{div}}_H D=-(\mathbb E D)\cdot h\). Applying this to \(T\), and using ordinary Gaussian integration by parts on \(hT\) followed by (13), gives
\[
 \mathbb E[D\cdot\nabla T]=(\mathbb E D)\cdot\mathbb E[hT]
 =(\mathbb E D)\cdot\mathbb E[\nabla T]=|\mathbb E D|^2.
\]
But \(D\cdot\nabla T=|D|^2+3D\cdot S(h,h)\ge|D|^2\) by (12). Thus \(\mathbb E|D|^2\le|\mathbb E D|^2\). The polynomial \(D\) is constant almost everywhere, hence everywhere, and vanishes by homogeneity. This proves the assertion on all \(V\).

It follows that the product has invariant inner product: \(L_h\) is self-adjoint for every \(h\). Indeed on the full space the gradient of the cubic \(T\) is now \(3S(h,h)\), whose derivative \(6L_h\) must be self-adjoint. Write \(h\circ k=S(h,k)\), \(h^2=h\circ h\). We have proved
\[
 h^2\in C\cap C^*,\qquad
 \langle h^2,w\rangle=\langle h,L_w h\rangle\quad(h,w\in V).             \tag{14}
\]

## 6. From optimal effects to the Jordan identity

Fix any \(h\) and its measurement (11). Merge effects with identical \(r_i\), preserving (7) and (11), so the scores are distinct. By (14), \(L_{w_i}\succeq0\) since \(w_i\in C^*\). Their sum is \(L_u=I\). By (11) and the equality \(Q(h)=h^2\),
\[
 \langle w_i,(h-r_i u)^2\rangle
 =p_i r_i^2-2r_i p_i r_i+r_i^2 p_i=0.
\]
Positivity forces \(L_{w_i}(h-r_i u)=0\), or \(L_h w_i=r_i w_i\). Thus the \(w_i\) are mutually orthogonal by self-adjointness. As \(\sum_i w_i=u\), we have
\[
 \|w_i\|^2=\langle u,w_i\rangle,\qquad
 \langle u,(L_{w_i}-L_{w_i}^2)u\rangle=0.
\]
The operator in parentheses is positive semidefinite since \(0\le L_{w_i}\le I\). Applying it to \(u\) now gives \(w_i^2=w_i\). For \(i\ne j\),
\(\langle w_j,L_{w_i}w_j\rangle=\langle w_i,w_j^2\rangle=0\), hence \(w_i\circ w_j=0\).

In particular **every** \(h=\sum r_iw_i\) belongs to a coordinatewise associative subalgebra spanned by idempotents. No smooth choice of this decomposition in \(h\) is needed. The identity
\[
 h^2\circ h^2=h\circ(h\circ h^2)
\]
holds for all \(h\); differentiating as a polynomial identity gives
\[
 4L_{h^2}L_h=L_{h\circ h^2}+L_h L_{h^2}+2 L_h^3 .
\]
Subtract the adjoint equation to obtain \(5[L_{h^2},L_h]=0\). This is the Jordan identity. Together with the unit and invariant Euclidean pairing this proves that \(V\) is a Euclidean Jordan algebra.

Its square cone is exactly \(C\). One inclusion is (14). Conversely if \(h\in C\), its above decomposition has \(r_i=w_i(h)/p_i\ge0\); hence \(h=(\sum\sqrt{r_i}\,w_i)^2\). Finally the particular invariant inner product need not be the spectral trace pairing, but the base is affinely isomorphic to the spectral trace-one base. Indeed for the standard trace pairing \((a,b)_\tau=\tau(a\circ b)\) let \(B>0\) be defined by \(\langle a,b\rangle=(Ba,b)_\tau\). The operators \(L_a\) are self-adjoint for both pairings [J], so \(B\) commutes with every \(L_a\), as do its real powers. In particular \(B(y^2)=(B^{1/2}y)^2\), by commuting \(B^{1/2}\) past each multiplier in turn. The same holds for \(B^{-1}\), so \(B\) is a cone automorphism. Since \(\tau(By)=(By,u)_\tau=\langle y,u\rangle\), it carries \(K\) onto the desired base.

## 7. Converse

Take any finite-dimensional Euclidean Jordan algebra with its spectral trace pairing and square cone. Recall [J] that the cone is self-dual, that any element admits a spectral expansion in an orthonormal frame of primitive idempotents summing to the unit \(e\), and that \(L_\rho\) for interior \(\rho\) is positive definite (the Peirce eigenvalues are \(\lambda_i\) and \((\lambda_i+\lambda_j)/2\)). Also \(P(a)=2L_a^2-L_{a^2}\) maps the square cone into itself, the standard quadratic-representation fact, verified directly in §2 of the companion paper as well.

For a trace-zero velocity \(v\) at \(\rho\) of trace one, let \(a=L_\rho^{-1}v\). In a frame \(c_i\) diagonalizing \(a\), measurement by the \(c_i\) gives scores \(a_i\) and Fisher value
\[
 \sum_i a_i^2(\rho,c_i)_\tau=(\rho,a^2)_\tau=(v,L_\rho^{-1}v)_\tau .
\]
Conversely when this value is one, the curve
\[
 P(\cos(\theta/2)e+\sin(\theta/2)a)\rho
 =\cos^2(\theta/2)\rho+\sin\theta\,v+\sin^2(\theta/2)P(a)\rho
\]
belongs to the cone and has trace one because \(P(a)\) is self-adjoint and \(P(a)e=a^2\). This realizes (3), giving the reverse bound, hence (2). Both the ellipse description and (1) transform by affine substitution, completing the equivalence.

## Sources and limits of claim

- [BLMR] D. Burns, N. Levenberg, S. Ma'u, Sz. Révész, [*Monge–Ampère measures for convex bodies and Bernstein–Markov type inequalities*](https://arxiv.org/pdf/0705.1095#page=13), Theorem 4.1. The maximal-inscribed-ellipse formula is the prior pluripotential input.
- S. Ma’u, [*Extremal functions for real convex bodies: simplices, strips, and ellipses*](https://arxiv.org/pdf/1908.07118#page=44), Theorem 12.4 and formula (6.6). For convex polytopes the extremal function is already given by a maximum over supporting simplices and strips (pullbacks of lower-dimensional simplices). Together with Baran’s simplex formula this gives a Fisher-type maximum on polytopes by taking the imaginary directional limit in barycentric coordinates. We do not assert priority for the Fisher representation (1) itself. The new direction claimed here is the reverse recognition of Jordan state bodies among arbitrary convex bodies, not the inscribed-ellipse theorem or the supporting-simplex method.
- [J] J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Chapters II–IV, in particular spectral trace, self-duality, quadratic representations and [Peirce decomposition](https://academic.oup.com/book/54470/chapter-abstract/422569105). See also [Lourenço, Theorem 28 and Proposition 29](https://arxiv.org/pdf/1712.06221#page=19).
- [P] F. Piazzon, [*Laplace Beltrami Operator in the Baran Metric and Pluripotential Equilibrium Measure: The Ball, the Simplex, and the Sphere*](https://doi.org/10.1007/s40315-019-00286-9), [author version](https://arxiv.org/pdf/1703.08392), Conjecture 1, Question 1, Definition 3 and the affirmative ball and simplex cases.
- The information metric on **given** Jordan algebras is prior work: F. M. Ciaglia, J. Jost, L. Schwachhöfer, [*Information Geometry, Jordan Algebras, and a Coadjoint Orbit-Like Construction*](https://arxiv.org/pdf/2112.09781), especially §4; see also their [earlier quantum-statistical construction](https://arxiv.org/pdf/2005.02023). The classical maximization viewpoint in quantum statistics goes back to [Braunstein–Caves](https://doi.org/10.1103/PhysRevLett.72.3439).
- Other Jordan recognition theorems impose different hypotheses. The classical Koecher–Vinberg correspondence uses homogeneity and self-duality. [Barnum–Hilgert](https://arxiv.org/abs/1904.03753) use strong symmetry and spectrality, obtaining simple Jordan bases or simplices. [Barnum–Ududec–van de Wetering](https://arxiv.org/abs/2306.00362) use homogeneity and pure transitivity. Here neither group action nor spectrality is assumed; orthogonal idempotents are obtained from (1) at a determinant center. No claim is made for a restricted collection of measurements.
- The reverse classification identifies the convex body directly from the pointwise quadratic maximum in (1). See the [companion paper](piazzon-counterexamples.md) for the differential and curvature tests.
