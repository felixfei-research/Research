# Counterexamples to Piazzon’s Baran Metric Conjecture and Einstein Question

**Author:** Felix Dongting Fei  
**Date:** December 17, 2026  
[PDF](piazzon-counterexamples.pdf) · [LaTeX](piazzon-counterexamples.tex) · [Cite](citation.bib)

## 1. Result

Piazzon [P, Conjecture 1 and Question 1] asks, respectively, about equilibrium orthogonal polynomials being Laplace–Beltrami eigenfunctions and about the Einstein equation for Riemannian Baran metrics. Both answers are negative even for **full-dimensional connected convex bodies** in ordinary real affine space, with ordinary total degree, no nonlinear embedding, and an analytic positive definite metric on the entire interior. There are simultaneous counterexamples in every real dimension \(d\ge3\), for instance
\[
 K=\{(z,p)\in\mathbb R^{d-1}\times\mathbb R: |z|\le p\le1\}.               \tag{1}
\]
Another family is the set of all real symmetric or complex Hermitian positive semidefinite matrices of trace one, of any matrix size \(n\ge3\).

We give a common classification. Let \(J\) be a finite-dimensional Euclidean Jordan algebra, with product \(\circ\), unit \(e\), spectral trace \(\tau\), inner product \(\langle a,b\rangle=\tau(a\circ b)\), cone of squares \(C\), and rank \(r=\tau(e)\). Set
\[
 K=\{\rho\in C:\tau(\rho)=1\},\quad U=\operatorname{int}_{\{\tau=1\}} K,
 \qquad L_\rho a=\rho\circ a .
\]
Identify \(\{\tau=1\}\) by an affine isometry with \(\mathbb R^d\), \(d=\dim J-1\ge2\). Thus we complexify the **affine coordinates** for the ordinary Siciak–Zaharjuta extremal function \(V_K\) on \(\mathbb C^d\); there are no further ambient polynomial relations.

**Theorem.** For \(\rho\in U\) and \(v\in e^\perp\),
\[
 \delta_K(\rho;v)^2
 =\left(\lim_{t\downarrow0}V_K(\rho+itv)/t\right)^2
 = g_\rho(v,v):=\langle v,L_\rho^{-1}v\rangle .                          \tag{2}
\]
The normalized equilibrium measure is normalized Riemannian volume. The following conditions are equivalent within this family:
1. \(r=2\) or \(J\) is the coordinatewise algebra \(\mathbb R^r\) up to Jordan isomorphism.
2. The equilibrium orthogonal polynomials admit an orthonormal eigenbasis of the Baran Laplacian compatible with the degree layers.
3. The interior differential expression \(\Delta_g\) preserves the space of affine functions.
4. The metric is Einstein with constant coefficient.

The positive cases are the ball and the simplex, up to affine maps, and have the known stronger eigenvalue property by total degree. In all other cases \(\Delta_g\) already takes some linear coordinate to a **nonaffine** function; also \({\mathrm{Ric}}_g(v,v)\) is unbounded over unit tangent vectors in the interior. The failures are independent of any boundary condition for the Laplacian. For complex density matrices (2) is the symmetric-logarithmic-derivative quantum Fisher metric, i.e. four times the Bures metric in the convention with squared line element \(\frac12\sum_{ij}|d\rho_{ij}|^2/(\lambda_i+\lambda_j)\).

The Jordan information metric and Bures curvature are prior subjects [CJS, D]. The point here is their identification with the **Baran** geometry, and the two resulting tests and classification. The reverse recognition theorem on all full-dimensional compact convex Baran bodies is proved in the [companion paper](classification.md). The counterexamples have algebraic equations vanishing on their boundaries; we do not impose equality of the boundary with an entire real algebraic zero set.

## 2. Jordan facts and the inscribed ellipse

We recall the standard Euclidean Jordan facts used below [J, CJS, L]. The product is commutative, not necessarily associative; the trace pairing is associative, so \(L_a\) is self-adjoint. The cone \(C\) is closed and self-dual. Each element can be diagonalized in a Jordan frame \(c_1,\ldots,c_r\) of orthogonal primitive idempotents summing to \(e\), orthonormal for the trace pairing. Membership in \(C\), respectively its interior, means nonnegative, respectively positive, eigenvalues. In particular the trace-one base is compact with interior in its affine space. In the orthogonal Peirce decomposition
\[
 J=\bigoplus_i\mathbb R c_i\ \oplus\!\!\bigoplus_{i<j} J_{ij},
 \qquad m_{ij}=\dim J_{ij},
\]
\(L_\rho\) for \(\rho=\sum\lambda_i c_i\) acts by \(\lambda_i\) on \(c_i\) and by \((\lambda_i+\lambda_j)/2\) on \(J_{ij}\). The commutators \([L_a,L_b]\) are derivations. These facts include direct sums and the exceptional algebra.

We use positivity of the quadratic representation \(P(a)=2L_a^2-L_{a^2}\), where \(a^2=a\circ a\). Here is a verification. In a frame diagonalizing \(a\), its multipliers are \(a_i^2\) and \(a_i a_j\), respectively. For nonzero eigenvalues write \(b_i=\log|a_i|\). Then \(P(a)\) is \(\exp(2L_b)\) times the sign automorphism fixing each \(c_i\) and multiplying \(J_{ij}\) by \({\mathrm{sgn}}(a_i){\mathrm{sgn}}(a_j)\). The latter preserves products by the Peirce rules: disjoint index pairs multiply to zero, a repeated pair has product in the two diagonal spaces, and two different pairs sharing one index multiply into the space of the remaining pair. For \(y'=L_b y\), put \(D=\frac12{\mathrm{dist}}(y,C)^2\). The spectral decomposition \(y=y_+-y_-\) into nonnegative parts gives the projection \(y_+\) by self-duality and orthogonality, with \(y_+\circ y_-=0\). Differentiating squared distance gives
\[
 D'=\langle-y_-,L_b y\rangle=\langle y_-,L_b y_-\rangle\le2\|L_b\|D.
\]
Thus the flow preserves the cone for positive times, proving positivity. Zero eigenvalues follow by continuity.

By [BLMR, Theorem 4.1], \(\delta_K(\rho;v)\le1\) exactly when some trace-zero \(b\) makes
\[
 E(t)=\rho+\sin t\,v+(1-\cos t)b\in K\qquad(t\in\mathbb R).                 \tag{3}
\]
This is the reciprocal maximal inscribed-ellipse parameter formula; smaller velocities are feasible by averaging the ellipse and its reflection in the parameter, with segments allowed. For any frame \(c_i\), projecting (3) onto \(c_i\) gives nonnegative sinusoids. With \(p_i=\langle\rho,c_i\rangle>0,\ v_i=\langle v,c_i\rangle,\ b_i=\langle b,c_i\rangle\) this implies \(v_i^2\le p_i^2+2p_i b_i\). Summing after division by \(p_i\) gives
\[
 \sum_i v_i^2/p_i\le1.                                                    \tag{4}
\]
Choose the frame diagonalizing \(a=L_\rho^{-1}v\), not necessarily \(\rho\). Then \(v_i=p_i a_i\), so the sum is \(\langle\rho,a^2\rangle=g_\rho(v,v)\). This is the measurement bound in this setting.

Conversely normalize \(g_\rho(v,v)=1\); then \(\langle\rho,a\rangle=\tau(v)=0\). The curve
\[
 P\big(\cos(t/2)e+\sin(t/2)a\big)\rho
 =\cos^2(t/2)\rho+\sin t\,v+\sin^2(t/2)P(a)\rho
\]
is positive, and has trace one since \(P(a)\) is self-adjoint and \(P(a)e=a^2\). It is (3) with \(b=(P(a)\rho-\rho)/2\), proving (2). The metric is analytic by inversion of the positive definite \(L_\rho\). By [BLMR, Theorem 1.1] the equilibrium density on \(U\) is proportional to the volume of the polar tangent unit ball, hence to \(\sqrt{\det g}\); there is no boundary mass. For matrices, the displayed curve is simply \(X(t)\rho X(t)\) with \(X(t)=\cos(t/2)I+\sin(t/2)a\).

## 3. The first polynomial layer

Represent covectors on \(\{\tau=1\}\) by elements \(H\in J\) modulo \(\mathbb R e\), writing \(f_H(\rho)=\langle H,\rho\rangle\). Formula (2) gives the inverse metric on this affine hyperplane:
\[
 A_\rho H=L_\rho H-f_H(\rho)\rho .                                        \tag{5}
\]
Indeed it is tangent, and pairing via (2) with any tangent \(v\) gives \(\langle H,v\rangle\). For an orthonormal basis of \(e^\perp\) the determinant is
\[
 \det A_\rho=r\det L_\rho
 =r\prod_i\lambda_i\prod_{i<j}\left(\frac{\lambda_i+\lambda_j}{2}\right)^{m_{ij}} .
                                                                            \tag{6}
\]
The first equality is the Schur complement of the \(1/r\) entry in the \(e/\sqrt r\) direction of \(L_\rho\); the second is the Peirce decomposition.

Use \(\Delta_g={\mathrm{div}}_g\nabla_g\). In flat affine coordinates,
\[
 \Delta_g f_H={\mathrm{div}}_{\mathrm{flat}}(A_\rho H)
       -\tfrac12 D_{A_\rho H}\log\det A_\rho .                             \tag{7}
\]
The divergence term is affine by (5). In a fixed frame, take \(H=\sum h_i c_i\) and evaluate on the diagonal trace-one simplex \(\rho=\sum\lambda_i c_i\). The derivative direction is diagonal with entries \(\lambda_i(h_i-f_H)\). By (6) the log derivative is
\[
 \sum_i h_i+\sum_{i<j}m_{ij}\frac{\lambda_i h_i+\lambda_j h_j}{\lambda_i+\lambda_j}
       -(\dim J) f_H .                                                    \tag{8}
\]
If \(r\ge3\) and \(m_{ij}>0\) for some pair, take \(H=c_i\), and let \(\lambda_i,\lambda_j\) tend to zero in different fixed positive ratios, all remaining entries tending to the same strictly positive limits of sum one. Only the term for this pair has a ratio-dependent limit. Thus (7) is not affine even on this slice.

If all off-diagonal spaces vanish, the frame itself spans the algebra with coordinatewise multiplication. Otherwise this argument applies whenever \(r\ge3\). An eigenbasis respecting degrees would preserve the constants plus the whole first layer, i.e. the affine functions: the equilibrium measure has positive density throughout \(U\). The contradiction holds even for an equation in the interior distributional sense, since the coefficients and functions are smooth there. This proves the negative spectral assertion.

## 4. The Einstein test

At a point with distinct positive \(\lambda_i\), take a radial direction, meaning tangent to the simplex of a fixed frame. Write \(x_i=\sqrt{\lambda_i}\), so the radial metric is \(4\sum_i dx_i^2\) on \(\sum_i x_i^2=1\). For any unit radial velocity, with \(\sum_i\dot x_i^2=1/4\), we claim
\[
 {\mathrm{Ric}}_g(\dot\rho,\dot\rho)
 =\frac{d-1}{4}
   +3\sum_{i<j}m_{ij}\frac{(x_i\dot x_j-x_j\dot x_i)^2}{(x_i^2+x_j^2)^2}.   \tag{9}
\]

Here are details to justify the curvature computation without assuming simultaneous diagonalizability off this slice. For each trace-orthonormal basis vector \(Z\) of \(J_{ij}\) let \(D_Z=4[L_Z,L_{c_i}]\). It is a skew-adjoint derivation sending \(c_i\) to \(Z\), \(c_j\) to \(-Z\), and every other frame member to zero, by the Peirce multipliers. With coordinates \(\theta_Z\), the maps
\[
 (\lambda,\theta)\longmapsto T(\theta)\sum_i\lambda_i c_i,\qquad
 T(\theta)=\exp\Big(\sum_Z\theta_Z D_Z\Big)
\]
give a local chart at \(\theta=0\): the angular derivatives there are \((\lambda_i-\lambda_j)Z\). The orthogonal automorphisms \(T\) preserve \(g\). The radial block is independent of \(\theta\), and the mixed block vanishes everywhere in the chart. Indeed \(T^{-1}\partial_\theta T\) is a derivation, so it carries \(c_i\) into the \(1/2\)-eigenspace of \(L_{c_i}\), by differentiating idempotence. These spaces are off-diagonal, orthogonal to the radial directions for (2).

Consequently the fixed-angle slices are totally geodesic, and a radial unit-speed geodesic has \(x''=-x/4\). At \(\theta=0\) the angular block is diagonal along it, with each length factor
\[
 F_{ij}=\sqrt2\,|\lambda_i-\lambda_j|/\sqrt{\lambda_i+\lambda_j}
\]
repeated \(m_{ij}\) times. An angular coordinate field along this geodesic is Jacobi, by varying the fixed angle. Its covariant derivative is \(F'_{ij}/F_{ij}\) times itself: the block form and the coordinate connection formula give the angular derivative matrix \(\tfrac12 g_{\mathrm{ang}}^{-1}\partial_t g_{\mathrm{ang}}\), without radial component. Hence the mixed sectional curvature is \(-F''_{ij}/F_{ij}\). For the two coordinates \(x_i,x_j\), the function \(F_{ij}\) is locally a constant times \(R\cos(2\phi)\) in plane polar coordinates. Its Euclidean Hessian vanishes on the radial argument and has value \(-3F_{ij}/R^2\) on a unit angular vector. The acceleration \(x''=-x/4\) contributes \(-F_{ij}/4\) by homogeneity. Thus the mixed curvature is
\[
 \frac14+3\frac{(x_i\dot x_j-x_j\dot x_i)^2}{(x_i^2+x_j^2)^2}.
\]
The \(r-2\) remaining orthogonal radial directions contribute \(1/4\) each by the sphere metric. This proves (9) with the sphere-positive curvature convention.

If \(m_{ij}>0\) and \(r\ge3\), let \(\lambda_i+\lambda_j\downarrow0\) with eigenvalues distinct and take \((\dot x_i,\dot x_j)=(-x_j,x_i)/(2\sqrt{x_i^2+x_j^2})\), other components zero. The extra term for this pair is \(3m_{ij}/(4(\lambda_i+\lambda_j))\), proving unbounded unit Ricci curvature and ruling out the Einstein equation.

For completeness, if \(r=2\), every trace-one element is \(e/2+y\) with \(\tau(y)=0\); the eigenvalues of \(y\) are \(\pm\|y\|/\sqrt2\). Positivity therefore gives a ball. For the coordinatewise algebra the base is a simplex. These two affirmative cases of both questions follow from [P, Theorems 1–2 and Proposition 1.1], or for the curvature from the round metric models. Rank one cannot have \(d\ge2\), by the spectral theorem. This completes the equivalences.

## 5. Explicit cone and matrix specializations

For (1) put \(k=d-1\ge2\). Use the spin factor \(\mathbb R\oplus\mathbb R^k\) with product \((a,u)\circ(b,v)=(ab+u\cdot v,av+bu)\), unit \((1,0)\), eigenvalues \(a\pm|u|\), and take its direct sum with \(\mathbb R\). A trace-one state is \(((p/2,z/2),1-p)\). It has rank-three ambient algebra and a nonzero off-diagonal Peirce space of dimension \(k-1\). To see the obstruction concretely write \(y=z/p\). By (2),
\[
 g=\frac{dp^2}{p(1-p)}+p\,g_{\mathrm{ball}}(y).
\]
Indeed in the spin component the state is \(p\sigma(y)\) of trace \(p\); \(L_{p\sigma}^{-1}=L_\sigma^{-1}/p\), \(L_\sigma^{-1}\sigma=e_{\mathrm{spin}}\), and \(d\sigma\) is trace zero, giving \(dp^2/p+p\,g_{\mathrm{ball}}\). The other component adds \(dp^2/(1-p)\). With \(p=\sin^2(t/2)\), the metric is \(dt^2+\sin^2(t/2)g_{\mathrm{ball}}\). Using \(\Delta_{\mathrm{ball}} y_j=-k y_j\) gives
\[
 \Delta_g z_j=\tfrac{1-k}{2}\frac{z_j}{p}-(1+k/2)z_j.
\]
The equilibrium density is proportional to
\[
 p^{(1-k)/2}(1-p)^{-1/2}(p^2-|z|^2)^{-1/2}\,dz\,dp .
\]
The Jacobi weights and second-order operators on a cone in Xu [X] are relevant prior work: this density has the form of his (3.1) with \(\mu=0,\ \gamma=-1/2,\ \beta=(1-k)/2\) (outside the stated \(\beta>-1\) range for \(k\ge3\)). His Theorem 3.2 treats \(\beta=0\) and Remark 3.1 discusses other \(\beta\); the obstruction here concerns the actual Baran Laplacian, even allowing different eigenvalues within a layer.

For symmetric or Hermitian matrices use the symmetrized matrix product, ordinary trace, \(r=n\) and \(m_{ij}=1\) or \(2\). Formula (6) recovers the familiar Bures volume density up to normalization, now as the ordinary pluripotential equilibrium law. The complex-matrix Ricci obstruction alone is already obtainable from Dittmann [D] once (2) is known. These examples and (1) are convex; no disconnected-set mechanism or change of polynomial grading is involved.

## Sources and scope of novelty

- [P] F. Piazzon, [*Laplace Beltrami Operator in the Baran Metric and Pluripotential Equilibrium Measure: The Ball, the Simplex, and the Sphere*](https://doi.org/10.1007/s40315-019-00286-9), [author version](https://arxiv.org/pdf/1703.08392), Conjecture 1, Question 1, Definition 3, Theorems 1–2 and Proposition 1.1.
- [BLMR] D. Burns, N. Levenberg, S. Ma'u, Sz. Révész, [*Monge–Ampère measures for convex bodies and Bernstein–Markov type inequalities*](https://arxiv.org/pdf/0705.1095), Theorems 1.1 and 4.1.
- [J] J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Chapters III–IV, especially the [Peirce decomposition](https://academic.oup.com/book/54470/chapter-abstract/422569105). [L] B. F. Lourenço, [*Amenable cones: error bounds without constraint qualifications*](https://arxiv.org/pdf/1712.06221#page=19), Theorem 28 and Proposition 29 for the spectral and trace conventions.
- [CJS] F. M. Ciaglia, J. Jost and L. Schwachhöfer, [*From the Jordan product to Riemannian geometries on classical and quantum states*](https://arxiv.org/pdf/2005.02023), especially §8; [*Information Geometry, Jordan Algebras, and a Coadjoint Orbit-Like Construction*](https://arxiv.org/pdf/2112.09781), Lemma 4.1, Proposition 4.5 and §§4.1–4.3. The Jordan-product geometry, its Fisher and Bures interpretations, and the algebraic facts above are not claimed new. For the measurement characterization in quantum statistics see also S. L. Braunstein and C. M. Caves, [*Statistical distance and the geometry of quantum states*](https://doi.org/10.1103/PhysRevLett.72.3439).
- [D] J. Dittmann, [*The Scalar Curvature of the Bures Metric on the Space of Density Matrices*](https://arxiv.org/pdf/quant-ph/9810012), Propositions 2–3. See also H.-J. Sommers and K. Życzkowski, [*Bures volume of the set of mixed quantum states*](https://arxiv.org/abs/quant-ph/0304041).
- &#91;X&#93; Y. Xu, [*Orthogonal polynomials and Fourier orthogonal series on a cone*](https://arxiv.org/pdf/1905.07587), §3.1.
- The contribution is the Baran identification and the classification of the two Piazzon properties within the Jordan state family.
