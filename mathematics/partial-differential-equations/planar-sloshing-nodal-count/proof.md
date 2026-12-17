# Simplicity and exact free-surface nodal counts for planar sloshing

**Felix Dongting Fei**  
December 17, 2026

**Abstract.** Consider a bounded simply connected planar container with a single straight free interval and a piecewise smooth cusp-free wall lying strictly on the water side of the free line except at the two contact points. Every positive sloshing eigenvalue is simple, and the free-surface trace of every nonzero eigenfunction is nonzero at both contacts. The \(n\)-th positive mode has exactly \(n\) interior free-surface zeros, all simple; the constant mode is not counted. The proof first uses a monotone weight in a conformal half-plane chart to exclude contact zeros, then uses a streamline crosscut and conformal deformation to count interior zeros on the free interval. This answers the boundary count and simplicity questions of Kozlov, Kuznetsov and Motygin for this class without a John condition.

Part I proves endpoint nonvanishing and simplicity. Part II uses the same endpoint lemma on suitable cut domains and proves the exact boundary count. Equation and section numbers are local to each part unless another part is named.

## Part I: Simplicity of the planar sloshing spectrum

### 1. Statement and relation to the question

Let \(W\) be the bounded simply connected water cross-section in Kozlov, Kuznetsov and Motygin [1, equations (1.1)–(1.4)]. Its boundary is piecewise smooth without cusps; its free surface \(F\) is one open interval on a straight line, and the remaining wall \(B\) is strictly on the water side of that line except for the two contact points. Let \(\nu\) denote the outward unit normal. We use the energy formulation of the sloshing problem:
\[
  \int_W\nabla u\cdot\nabla v=\lambda\int_F uv\,ds
  \quad(v\in H^1(W)),\qquad 0\ne u\in H^1(W),\quad \lambda>0. \tag{1}
\]
The test \(v=1\) imposes \(\int_Fu\,ds=0\). Thus (1) is the harmonic Steklov condition on \(F\), the homogeneous Neumann condition on \(B\), and the original mean-zero convention at positive eigenvalues. The additional zero eigenvalue in the unconstrained formulation consists of constants.

**Theorem.** In the above class, the trace of every nonzero eigenfunction in (1) has a continuous limit distinct from zero at either contact point. Consequently every positive sloshing eigenvalue is simple.

This answers the second open question in [1, §4(a)]. The sign-change count on \(F\) is proved in Part II. Neither part asserts that extremes always occur at the contact points.

### 2. A strictly monotone half-line weight

Reflect the physical coordinates as necessary so that \(W\subset\mathbb H=\{z:\operatorname{Im}z>0\}\) and \(F\subset\mathbb R\). Let \(f:\mathbb H\to W\) be a Riemann map, normalized so that \((-\infty,0)\) maps onto \(F\). The finite endpoint \(0\) corresponds to the right contact point, and \(\infty\) to the left contact point. On each open part of the interval, Schwarz reflection gives an analytic extension and \(f\) is real there.

We will use only the local, weak form of conformal corner regularity: \(f\) is Hölder continuous at the contact prime end corresponding to \(0\), and \(f(-1/z)\) is Hölder continuous at the prime end corresponding to \(z=0\) for the other contact point. In the piecewise smooth, noncuspidal setting this follows from the standard boundary regularity at a corner (see [7, Chapters 2–3]). An alternative justification is to cut out a small local Jordan sector bounded by the two wall arcs and a smooth crosscut. Its boundary has bounded turning: on one regular arc, chord and local arclength are comparable; across a positive opening angle, the sum of the two short arclengths to the vertex is bounded by a constant times the chord. Away from those neighborhoods one uses compactness. The sector is a quasidisk by Ahlfors' bounded-turning criterion; its Riemann map is Hölder at the corner by quasiconformal extension and the Hölder estimate for quasiconformal maps [7, Chapter 5]. The change from this local map to the normalized global map extends analytically across the real line near the prime end by Schwarz reflection. Indeed, the preimage of a sufficiently small half-neighborhood stays in that sector, and the transition map is continuous and real on both real sides of the preimage corner. Thus the estimate is local to the contact sector and does not require a global parametrization by a depth graph or a quantitative lower bound on the contact angles across all containers. On the interior of \(F\) there is one prime end over each point because the boundary is locally a straight interval with water only on one side; its preimage is a single interval on the real boundary circle.

Write \(b(t)=\operatorname{Im}f(t)\) for the boundary trace of the bounded positive harmonic function \(\operatorname{Im}f\). Then \(b=0\) on \((-\infty,0)\), \(b\ge0\) elsewhere, and \(b\) is not zero almost everywhere. By the half-plane Poisson formula and the Cauchy–Riemann equations, for \(x<0\)
\[
  w(x):=f'(x)
   =\frac1\pi\int_0^\infty\frac{b(t)}{(t-x)^2}\,dt,\qquad
  w'(x)=\frac2\pi\int_0^\infty\frac{b(t)}{(t-x)^3}\,dt>0. \tag{2}
\]
Differentiation is justified on compact negative intervals by boundedness of \(b\) and integrability at infinity. In particular \(w>0\), \(ds=w(x)\,dx\) on \(F\), and \(\int_{-\infty}^0w(x)\,dx=|F|\).

Choose numbers \(0<\theta_0,\theta_\infty<1\) smaller than the contact Hölder exponents if needed. The contact estimates give \(b(t)=O(t^{\theta_0})\) as \(t\downarrow0\), and \(b(t)=O(t^{-\theta_\infty})\) as \(t\to+\infty\). Substituting \(t=rs\) in (2) and splitting at \(t=1\) gives
\[
  w(-r)=O(r^{\theta_0-1})\quad(0<r\le1),\qquad
  w(-r)=O(r^{-1-\theta_\infty})\quad(r\ge1). \tag{3}
\]
For the first estimate the rescaled integral \(\int_0^\infty s^{\theta_0}(1+s)^{-2}ds\) is finite; for the second it is \(\int_0^\infty s^{-\theta_\infty}(1+s)^{-2}ds\). These bounds are upper bounds only. In particular the proof below does not use a full corner expansion.

### 3. The legitimate half-plane tangential equation

Take a real eigenfunction \(u\) in (1), set \(U=u\circ f\), and denote its boundary trace by \(a\). Its Dirichlet energy is finite by conformal invariance. Locally \(U\) is in \(H^1\) up to the line: on any finite vertical rectangle, integrate \(U_y\) from a fixed interior horizontal line and apply Cauchy–Schwarz to obtain a uniform local \(L^2\) bound as \(y\downarrow0\). On the open interval \(x<0\) the trace agrees with the pullback of the physical trace by local boundary regularity of \(f\). In particular
\[
     \int_{-\infty}^0 w(x)|a(x)|^2\,dx=\int_F|u|^2\,ds<\infty. \tag{4}
\]

For \(\psi\in C_c^\infty(\overline{\mathbb H})\), its pullback by \(f^{-1}\) is a permissible physical test: it is bounded and its Dirichlet integral is finite by conformal invariance. Change variables in (1) to obtain
\[
  \int_{\mathbb H}\nabla U\cdot\nabla\psi
   =\int_{\mathbb R}g(x)\psi(x,0)\,dx,\qquad
  g=\lambda\,\mathbf 1_{(-\infty,0)} w a . \tag{5}
\]
Thus the outward normal derivative, \(-U_y\), is \(g\) in the weak sense. Weighted Cauchy–Schwarz in (4) shows that \(g\in L^1(\mathbb R)\), \(\int_{\mathbb R}g=0\), and \(\int |x|^\delta|g(x)|dx<\infty\) for some \(0<\delta<\theta_\infty/2\), by (3). The bounds (3) also give \(w\in L^p(-\infty,0)\) for some \(p>1\); weighted Hölder in (4) now gives \(g\in L^q\), with \(q=2p/(p+1)\in(1,2)\).

For completeness we obtain the trace derivative without an undetermined affine or polynomial term. Put
\[
   U_0(z)=-\frac1\pi\int_{\mathbb R} g(t)\log|z-t|\,dt\qquad(z\in\mathbb H).
\]
This potential is defined by the moment bound just proved and is harmonic in \(\mathbb H\). In the Fourier convention \(\widehat g(\xi)=\int e^{-ix\xi}g(x)dx\), let \(H\) be the Hilbert transform with multiplier \(-i\,\operatorname{sgn}\xi\). The differentiated potential has
\[
  -(U_0)_y=P_y*g,\qquad
  (U_0)_x=-Q_y*g=-P_y*(Hg), \tag{6}
\]
with \(P_y(x)=y/[\pi(x^2+y^2)]\) and \(Q_y(x)=x/[\pi(x^2+y^2)]\). These are identities in the interior, or in \(L^q\) on each horizontal line. To verify finite energy, note that \(\widehat g(\xi)=O(|\xi|^\delta)\) near zero by the mean-zero and moment estimates. At large frequencies Hausdorff–Young gives \(\widehat g\in L^{q/(q-1)}\), an exponent greater than \(2\). Hölder's inequality therefore makes \(|\widehat g(\xi)|^2/|\xi|\) integrable at large frequencies as well. From (6) and Plancherel,
\[
 \int_{\mathbb H}|\nabla U_0|^2
   =\frac1{2\pi}\int_{\mathbb R}|\widehat g(\xi)|^2\frac{d\xi}{|\xi|}<\infty. \tag{7}
\]
Integrating by parts above \(y=\varepsilon\) and passing to \(0\) shows that \(U_0\) has the same weak datum \(g\) in (5), since \(P_\varepsilon*g\to g\) in \(L^q\). The difference \(U-U_0\) has zero weak normal derivative and finite Dirichlet energy. Its even reflection is harmonic on \(\mathbb R^2\), as follows by applying (5) to the sum of a test function and its reflection. Its first derivatives are entire harmonic functions in \(L^2\); the mean value estimate on arbitrarily large disks shows that both are zero. Thus \(U-U_0\) is a constant, not an affine germ.

Taking the boundary limit in (6), with \(P_y*(Hg)\to Hg\) in \(L^q\), proves the distributional identity
\[
                              a'=-Hg. \tag{8}
\]
It also proves \(a\in W^{1,q}_{\rm loc}(\mathbb R)\), so \(a\) has a unique continuous representative. If a pointwise solution value is preferred, \(U_0\) itself extends continuously to finite real points: on compact source intervals this follows from the local \(L^{q/(q-1)}\) continuity of the logarithmic kernel, using Hölder's inequality; the remaining integral is continuous by the positive moment bound. In particular the finite contact value can equally be taken as the physical limit at that contact sector.

### 4. A zero at the finite contact point is impossible

Assume \(a(0)=0\). The one-dimensional Sobolev estimate and (8) give \(a(x)=O(|x|^\gamma)\) near \(0\), initially with \(\gamma=1-1/q>0\). If this holds for some \(\gamma<1/2\), (3) implies
\[
                      g(x)=O(|x|^{\theta_0+\gamma-1})
                      \qquad(x\uparrow0).
\]
Away from \(0\), \(g\in L^1\cap L^2\), since \(w\) is bounded on each interval \((-\infty,-\varepsilon]\) and (4) holds. Define \(\gamma_*=\min(1/2,\gamma+\theta_0/2)\) and \(r_*=(1-\gamma_*)^{-1}\). The strict inequality \(\gamma_*<\theta_0+\gamma\) gives \((\theta_0+\gamma-1)r_*>-1\), so \(g\in L^{r_*}(\mathbb R)\). Hilbert-transform boundedness on \(L^{r_*}\), (8), and the Sobolev estimate from \(0\) now give \(a(x)=O(|x|^{\gamma_*})\). After finitely many steps \(g,a'\in L^2\) and \(a(x)=O(|x|^{1/2})\). In particular,
\[
                     w(x)a(x)^2=O(|x|^{\theta_0})\longrightarrow0
                     \quad(x\uparrow0). \tag{9}
\]

For real \(g\in L^2\), Hilbert-transform skew-adjointness gives
\(\int_{\mathbb R}g\,a'=-\int_{\mathbb R}g\,Hg=0\).
Since \(w a^2\) is nonnegative and integrable by (4), choose \(A_j\downarrow-\infty\) with \(w(A_j)a(A_j)^2\to0\). Choose \(B_j\uparrow0\) through negative values. On \([A_j,B_j]\), \(w\) is smooth and \(a\) is absolutely continuous, hence
\[
   \int_{A_j}^{B_j}w'(x)a(x)^2\,dx
    =[w(x)a(x)^2]_{A_j}^{B_j}
      -\frac2\lambda\int_{A_j}^{B_j}g(x)a'(x)\,dx .
\]
The boundary terms vanish by the chosen subsequence and (9); \(ga'\in L^1\), and the left integrands are nonnegative by (2). Passing to the limit gives
\[
                    \int_{-\infty}^{0} w'(x)a(x)^2\,dx=0 .
\]
Strict positivity in (2) forces \(a=0\) on the free half-line. Equation (1) tested against \(u\) then implies \(\nabla u=0\), and its trace forces \(u=0\), a contradiction.

Reflection in a vertical line exchanges the contact points without changing the problem and gives the same conclusion at the other point. On a real eigenspace, evaluation at one contact is a linear functional with zero kernel; consequently its dimension is at most one. The coefficients and conditions are real, so complexification has the same multiplicity. This proves the theorem.

### 5. Comparison and half-disk normalization

The all-mode single- and symmetric double-gap results in an *unbounded constant-density half-plane* precede this result: Kuznetsov and Motygin [2, §3.3 Lemma 3.1 and §5] use an endpoint singular coefficient in the constant-coefficient model. The bounded-container fundamental-eigenvalue statement and its proof history appear in [1,3], with the general fundamental result clarified by [3]. The high-index simplicity result in [4, Corollary 1.2.10] has geometric angle hypotheses and leaves finite indices open. Ghimenti, Micheletti and Pistoia [5, Theorem 2] get simplicity after arbitrarily small generic perturbations, not for each specified flat-surface container. Fontelos, Lecaros, López-Ríos and Pérez [6, (15)–(16)] already give the conformal airfoil/Hilbert representation; their Theorem 1 concerns approximate controllability, not this endpoint obstruction. The endpoint-functional strategy is analogous to the fractional Dirichlet interval argument in [8], for a different eigenvalue problem with zero exterior trace. Sun [9] addresses disk boundary partitions and relaxed variable densities, outside the present fixed planar flat-surface class. The added step here is the strict geometric monotonicity (2) after placing one contact point at infinity, and its use at a possibly singular endpoint of the weighted mixed problem.

As a check of the normalization, on the upper unit semidisk let \(T(w)=(1+w)/(1-w)\), which maps it to the first quadrant. Then \(f(z)=(\sqrt{-1/z}-1)/(\sqrt{-1/z}+1)\) satisfies the chosen normalization. For \(x=-r<0\),
\[
  f(-r)=\frac{1-\sqrt r}{1+\sqrt r},\qquad
  w(-r)=\frac{1}{\sqrt r(1+\sqrt r)^2},\qquad
  w'(-r)=\frac{1+3\sqrt r}{2r^{3/2}(1+\sqrt r)^3}.
\]
The weight is positive and strictly increasing in \(x\), its integral is \(2\), and the two contact powers are \(r^{-1/2}\) and \(r^{-3/2}\), as expected. These are normalization checks, not inputs to the general proof.

### References

1. V. Kozlov, N. Kuznetsov and O. Motygin, *On the two-dimensional sloshing problem*, Proc. Roy. Soc. A **460** (2004), 2587–2603, especially (1.1)–(1.4) and §4(a). <https://doi.org/10.1098/rspa.2004.1303>
2. N. Kuznetsov and O. Motygin, *The Steklov problem in a half-plane: the dependence of eigenvalues on a piecewise-constant coefficient*, Zap. Nauchn. Sem. POMI **297** (2003), 162–190; J. Math. Sci. **127** (2005), 2429–2445. <https://www.mathnet.ru/php/archive.phtml?jrnid=znsl&option_lang=eng&paperid=1221&wshow=paper>
3. V. Kozlov, N. Kuznetsov and O. Motygin, *Erratum: On the two-dimensional sloshing problem*, Proc. Roy. Soc. A **467** (2011), 2427–2430, <https://doi.org/10.1098/rspa.2011.0008>; N. Kuznetsov, *The fundamental eigenfrequency is simple in the two-dimensional sloshing problem*, <https://arxiv.org/abs/2305.12949>.
4. M. Levitin, L. Parnovski, I. Polterovich and D. A. Sher, *Sloshing, Steklov and corners: Asymptotics of sloshing eigenvalues*, <https://arxiv.org/abs/1709.01891>.
5. M. Ghimenti, A. M. Micheletti and A. Pistoia, *On the simplicity of the sloshing eigenvalues*, <https://arxiv.org/abs/2603.09857>.
6. M. Fontelos, R. Lecaros, J. López-Ríos and A. A. Pérez, *On the unique continuation property for the two-dimensional sloshing problem*, Z. Angew. Math. Phys. (2025), <https://doi.org/10.1007/s00033-025-02496-9>.
7. C. Pommerenke, *Boundary Behaviour of Conformal Maps*, Grundlehren **299**, Springer (1992), <https://doi.org/10.1007/978-3-662-02770-7>.
8. M. Kwaśnicki, *Simplicity of eigenvalues of the fractional Laplace operator in an interval*, <https://arxiv.org/abs/2311.00713v2>.
9. J. Sun, *Extremal Steklov–Neumann boundary partitions of the disk*, <https://arxiv.org/abs/2612.11040v2>.

## Part II: Exactly \(n\) sign changes in the \(n\)-th planar sloshing mode

### 1. Statement and normalization

Let \(W\) be a bounded simply connected planar water domain of [KKM, (1.1)–(1.4)], with piecewise smooth cusp-free wall, and a single straight free interval \(F=(a,b)\times\{0\}\). Take \(W\) in \(y<0\), so the outward normal on \(F\) points upwards. In the energy formulation, a positive mode has
\[
  \int_W \nabla u\cdot\nabla\psi=\lambda\int_Fu\psi,\qquad
  0\ne u\in H^1(W),\quad\lambda>0,\quad \psi\in H^1(W).
  \tag{1}
\]
Thus \(\int_Fu=0\). Order the **positive** eigenvalues as \(\lambda_1,\lambda_2,\ldots\), as in [KKM, (1.5)], not counting the constant eigenfunction as mode 1.

**Theorem.** For every \(n\ge1\), a real eigenfunction for \(\lambda_n\) has exactly \(n\) zeros in the open interval \(F\), all simple. Its trace is nonzero at both contact points. In particular it has exactly \(n\) sign changes, strengthening the requested upper bound in [KKM, §4(a)]. No John condition is needed.

The proof separates two issues. A potential multiple zero of \(u|_F\) generates an interior streamline that can become an insulated wall of a smaller single-surface container. In that smaller container the purported zero would be a contact point, which is impossible. To count the remaining simple zeros, we give an explicit conformal path from each container to the same half-disk, with spectral and trace continuity even at differing contact angles. The proof does not claim that nodal lines of \(u\) cannot have both ends on \(F\); the construction of [KKM, §2] is compatible with the result.

### 2. Contact tools; no regularity lost at a wall junction

We recall the exact part of Part I, Sections 2–4 used below. It applies to a conformally parametrized bounded water domain \(D\) with one straight free segment \(I\) and no additional free segments. Only local Hölder regularity of the conformal map at the two free endpoints is needed; this holds when the two arcs adjacent to each endpoint are smooth with a positive noncuspidal angle, as explained in Part I, Section 2. The *rest* of the insulated wall can be nonsmooth. Assume that the solution has finite energy and satisfies (1) at least for bounded \(H^1(D)\) tests, with trace in \(L^2(I)\). In applying the endpoint lemma to a new cut domain, we will verify this weaker identity rather than asserting a global boundary regularity condition on that domain.

Reflect the physical picture to put the water above the real axis for the conformal calculation, and parametrize by \(f:\mathbb H\to D\) with \(f((-\infty,0))=I\), one contact at \(0\), the other at infinity. If \(b(t)=\operatorname{Im}f(t)\) in these reflected coordinates, \(b\ge0\), with \(b=0\) on the free half-line. Since \(\operatorname{Im}f\) is bounded positive harmonic, the Poisson formula and reflection across the open free boundary yield
\[
 w(x)=f'(x)=\frac1\pi\int_0^\infty\frac{b(t)}{(t-x)^2}\,dt>0,\qquad
 w'(x)>0\quad(x<0).
 \tag{2}
\]
In particular \(w(x)\) has a positive lower bound as \(x\uparrow0\) from any fixed short interval, even if it is unbounded at the endpoint. Local corner Hölder regularity at finite and infinite ends gives positive exponents \(\theta_0,\theta_\infty<1\) such that
\[
 w(-r)=O(r^{\theta_0-1})\ (r\downarrow0),\qquad
 w(-r)=O(r^{-1-\theta_\infty})\ (r\to\infty).
 \tag{3}
\]
The estimates follow by splitting the integral in (2) at \(t=1\) and scaling \(t\) by \(r\), using the corresponding bounds on \(b(t)\). No hypothesis about derivative behavior at a junction of two insulated walls is used.

For \(U=u\circ f\), write \(A\) for its boundary trace and \(g=\lambda\mathbf 1_{(-\infty,0)}w A\) for the weak Neumann datum on the reference line. In particular \(\int g=0\). The bounded finite-energy test \(\psi\circ f^{-1}\) for \(\psi\in C_c^\infty(\overline{\mathbb H})\) suffices to obtain this datum; compactness of its support in physical coordinates is not required. By \(\int w|A|^2<\infty\), (3) yields \(g\in L^1\cap L^q\) for some \(q>1\) and a positive absolute moment. The half-plane identities of Part I, Section 3 give
\[
 U(z)=-\frac1\pi\int_{\mathbb R}g(t)\log|z-t|\,dt+\text{constant},
 \qquad A'=-Hg .
 \tag{4}
\]
Here \(H\) is the Hilbert transform with kernel \(1/(\pi x)\). For clarity, the Neumann potential in (4) has finite energy by \(\int |\widehat g(\xi)|^2\,d\xi/|\xi|<\infty\); the zero mean and positive moment control small frequencies and the \(L^q\) bound with \(1<q<2\) controls large ones. The difference from \(U\) is a finite-energy harmonic function with zero weak normal derivative, hence constant by even reflection and the whole-plane mean value property for its \(L^2\) derivatives. The trace of \(U\) is continuous at every finite boundary point by the local log potential estimate, and also at the other contact by interchanging the endpoints. The endpoint argument in Part I, Section 4 proves that \(A(0)\ne0\): if \(A(0)=0\), the Hölder estimate from \(A'\in L^q\) and (3) bootstrap in finitely many steps to \(g,A'\in L^2\) and \(A(x)=O(|x|^{1/2})\) at zero. Then \(\int gA'=-\int gHg=0\) and integration by parts with \(g=\lambda wA\) give \(\int_{-\infty}^0w' A^2=0\), since \(wA^2\to0\) at zero and along a sequence at infinity by integrability. Thus \(g=0\) and (4) makes \(U\) constant, whose free trace must be zero. This is a contradiction. The result at the other contact follows by interchanging endpoints. In the original cusp-free containers it gives simplicity because evaluation at either endpoint is injective on a real eigenspace.

We also need an interior sign fact about the stream function near the **old** contacts of \(W\). On \(W\), let \(v\) be the harmonic conjugate of \(u\), with additive constant fixed to zero on the rigid wall. In the conformal upper-half-plane chart, up to the sign due to reflecting physical coordinates, its trace is
\[
 V(x)=-\int_x^\infty g(t)\,dt .
\]
Indeed the imaginary part of the analytic \(-\pi^{-1}\int g(t)\log(z-t)dt\), for the branch with argument in \((0,\pi)\), is the Poisson extension of this trace. This follows also directly by Fubini from the Poisson formula for \(\pi\mathbf 1_{x<t}\). Thus \(V\) is bounded and continuous, vanishes on \(x>0\), and tends to zero both at \(0\) and at infinity. In the physical coordinates below \(F\), \(v_x=-\lambda u\) on \(F\).

Since \(A(0)\ne0\), changing the sign in this paragraph if necessary gives \(V(-r)\ge c_1 r\) for all \(0<r<r_0\), by the integral of \(g=\lambda w A\) from \(-r\) to \(0\) and the positive lower bound from (2). For \(z=x+iy\in\mathbb H\) small, the negative contribution to the Poisson formula from \(t\le-r_0\) is at most \(C y\) in absolute value. The positive contribution from \(t=-r\), \(2|z|\le r\le r_0\), is at least
\[
 c_2 y\int_{2|z|}^{r_0}\frac{dr}{r}=c_2 y\log\frac{r_0}{2|z|}.
\]
Here \((x+r)^2+y^2\le C r^2\). All remaining contributions near \(t=0\) on the free half-line are nonnegative and the wall trace is zero. Hence \(v\) has one strict sign at all interior points in a neighborhood of this contact. Use the other normalization to reach the same conclusion at the other contact, with its own sign. In particular **no interior \(v=0\) arc can run into an old contact point**. For a nonzero level \(v=c\), its arcs cannot reach an old contact point because the continuous limit there is zero.

### 3. All free-surface zeros are simple

#### Local structure of streamlines

Work in the physical coordinates \(y<0\). On the open free interval, Robin regularity and continuation show that \(u,v\) are real analytic across the line locally; see also [K, §2]. One can reflect \(u_y-\lambda u\) oddly after local smooth boundary regularity, and then integrate the resulting first-order inhomogeneous equation in \(y\) from an interior line. The harmonic conjugate then extends there as well.

Let \(x_0\in F\) be a zero of the surface trace of order \(m\ge1\), with \(c=v(x_0,0)\). For \(z=(x-x_0)+iy\), the local analytic function \(\mathcal U=u+iv\) has the form
\[
 \mathcal U(z)-ic
   =p_m z^m+\left(p_{m+1}-\frac{i\lambda p_m}{m+1}\right)z^{m+1}
      +O(z^{m+2}),\qquad p_m\ne0,\quad p_m,p_{m+1}\in\mathbb R .
 \tag{5}
\]
Indeed \(u(x,0)\) has these real Taylor coefficients and \(v_x=-\lambda u\) on the line. Write \(\mathcal U(z)-ic=p_m\zeta(z)^m\) with the holomorphic root \(\zeta(z)=z+O(z^2)\). The level \(v=c\) consists locally of the \(2m\) rays \(\arg\zeta=j\pi/m\) mapped back by \(\zeta^{-1}\). The two potentially horizontal rays, corresponding to real \(\zeta=\sigma\), actually lie outside the water:
\[
 \operatorname{Im}\zeta^{-1}(\sigma)
      =\frac{\lambda}{m(m+1)}\sigma^2+O(|\sigma|^3)>0
        \quad(0<|\sigma|\ll1).
 \tag{6}
\]
All other rays have nonzero angle with the free surface. In particular if \(m=1\) no interior arc of the level can end at \(x_0\); if \(m\ge2\) it has \(m-1\) entering rays there. At a point on \(F\) where \(u\ne0\), \(v_x=-\lambda u\ne0\), so any level line meeting \(F\) is transverse there. Consequently an interior level line meeting the open free segment always reaches it with a positive nonzero angle, including at a multiple zero.

#### Following a ray and cutting the correct side

Suppose \(m\ge2\) at \(x_0\) and start along one entering ray of the level \(v=c\). The component can be followed to a *distinct* boundary point by a simple arc whose interior lies in \(W\). Here are the global details. In the normalized half-plane chart, the level is harmonic and real analytic in the interior. Away from the two old contacts it has analytic continuation across the reference real boundary: on the free half-line this follows from the physical local extension above and Schwarz reflection of \(f\); on the insulated half-line \(v=0\) so reflect it oddly. By the last paragraph of Section 2, the **interior** level graph avoids a neighborhood of each old contact, also when \(c=0\). Thus the part relevant to this ray is contained in a compact region, and its possible boundary endpoints are away from the contacts. Critical points are isolated, and finitely many on this compact region by the analytic continuation. Local level sets have finitely many arcs at each critical point, and a single smooth arc at regular points. Compactness gives a finite graph for the interior arcs and their endpoints. When \(c=0\), a wall interval lying identically on the level is not included as an interior edge: an interior arc can meet it only at a zero of the normal derivative of \(v\), a critical point of the reflected harmonic function. In the open free segment, level endpoints are isolated since a constant \(v\) there on an interval would give \(u=u_y=0\) there, hence \(u\equiv0\).

No interior vertex can be a leaf, by the usual local structure of harmonic level lines. Nor can there be a cycle of these interior edges, including an arc returning to its only boundary endpoint: a simple such cycle bounds a region within the half-plane on which \(v=c\) by the maximum principle, impossible. It follows that the chosen ray leads, possibly through finitely many interior critical vertices, along a simple arc whose other endpoint is a different boundary point. Its image in \(W\) is a crosscut, by the Jordan boundary correspondence or equivalently by taking the crosscut in the prime-end disk and then using the ordinary wall arcs of \(W\). At the open free segment its angle is nonzero by (6).

If the other endpoint is also on \(F\), choose the side of the crosscut with just the free subinterval between its two endpoints. If the other endpoint is on the rigid wall, a crosscut side has as its free segment the interval from \(x_0\) to one of the original contacts; choose either such side. In both cases we obtain a bounded simply connected subdomain \(D\) with one free segment \(I\), and \(x_0\) is a contact point. Both free contacts are regular for the endpoint argument in Section 2: the new ones have a positive angle between the straight surface and an analytic level arc, and any inherited contact has its original geometry. This does not require smoothness of the new cut at a junction with the old rigid wall.

#### The inherited variational equation

The restriction of \(u\) to \(D\) is bounded, has finite energy and is nontrivial by unique continuation. Its trace on \(I\) is in \(L^2(I)\). It satisfies (1) with \(D,I\) and bounded \(H^1(D)\) tests. Away from the finitely many new cut vertices and endpoints this follows by smooth integration on the new boundary, since the normal derivative of \(u\) vanishes on a regular level arc of \(v\) by the Cauchy–Riemann equations. In a neighborhood on any inherited wall portion the subdomain coincides locally with \(W\) on that side, so use the original weak identity with a localized test. The same argument applies on the open new free interval and at interior points. To combine these local identities, first multiply a bounded \(H^1(D)\) test by logarithmic cutoffs that vanish within radius \(\varepsilon^2\) of the omitted points and equal one beyond radius \(\varepsilon\). Each cutoff has gradient norm \(O(|\log\varepsilon|^{-1/2})\) in the plane. The products converge in \(H^1(D)\) by boundedness of the test and dominated convergence on its gradient, and the free trace integrals converge by dominated convergence. This proves the asserted weak identity; in particular the constant test gives \(\int_Iu=0\). A possible nonsmooth meeting of insulated arcs therefore introduces no hidden boundary flux or extra free interval.

Apply the endpoint result of Section 2 to this subdomain. It says \(u(x_0,0)\ne0\), a contradiction. Thus no multiple zero on the open original \(F\) exists. This also excludes two nodal arcs of \(u\) emerging from one point of the open free surface: at a simple trace zero the level \(u=0\) is locally a single smooth curve with a single entering ray.

### 4. A conformal deformation and count stability

It remains to identify the number of simple zeros. We exhibit a single family for each \(W\) and track the \(n\)-th eigenfunction all the way to its endpoints. In particular we do not assume a perturbation topology on arbitrary changing walls.

Reflect \(W\) across \(F\) and join the two open halves along \(F\) to obtain a bounded symmetric simply connected domain \(\widehat W\). For a topological proof of simple connectedness, take a thin variable-width open collar of \(F\) of the form \(a<x<b,\ |y|<\epsilon(x)\) entirely in the joined domain. Its intersections with the two halves are simply connected. The two open sets obtained by adding this collar to each half are simply connected and have the collar as intersection. The conclusion follows by van Kampen. Normalize a Riemann map \(f:\mathbb D\to\widehat W\) by \(f(0)\in F\), \(f'(0)>0\) real. Uniqueness gives \(f(\bar z)=\overline{f(z)}\); injectivity gives \(f((-1,1))=F\) and \(f(\mathbb D^-)=W\), where \(\mathbb D^-=\mathbb D\cap\{y<0\}\).

On the fixed half-disk take
\[
 f_t(z)=\frac{f(tz)-f(0)}{t}\quad(0<t\le1),\qquad f_0(z)=f'(0)z .
 \tag{7}
\]
Each image \(W_t=f_t(\mathbb D^-)\) is an admissible water domain: for \(t<1\) the wall is analytic up to right-angle contacts, and at \(t=1\) it is the original domain up to translation. At \(t=0\) it is a scaled half-disk. The surface mass pulled back to \((-1,1)\) is \(w_t(x)\,dx\), with \(w_t(x)=f'(t x)>0\) for all \(0\le t\le1\). Weights are smooth locally on the open interval and converge there in every \(C^k\) norm as \(t\) varies. At the two physical contact points, local Hölder regularity for \(f|_{\mathbb D^-}\) with some \(0<\gamma<1\) follows as in Section 2 and extends to \(\mathbb D\) from symmetry. Cauchy's derivative estimate on a disk of radius proportional to \(1-|x|\) then gives \(|f'(x)|\le C(1-|x|)^{\gamma-1}\). Since \(1-t|x|\ge1-|x|\), this bounds \(w_t\) uniformly by the same integrable power. Hence \(w_t\) is continuous in \(L^p(-1,1)\) for some fixed \(p>1\).

#### The positive spectrum on a fixed space

Use the quotient Hilbert space \(\mathcal H=H^1(\mathbb D^-)/\mathbb R\), with the Dirichlet energy as its inner product. Write \(I_0=(-1,1)\), and let \(b_t\) be the positive compact quadratic form given by
\[
 b_t(U,V)=\int_{I_0} w_t UV-
              \frac{\left(\int_{I_0}w_t U\right)\left(\int_{I_0}w_t V\right)}
                   {\int_{I_0}w_t}.
 \tag{8}
\]
All boundary functions in (8) are traces. This form is well-defined modulo constants. The trace of \(H^1\) on a fixed straight boundary segment in two dimensions embeds compactly in every finite \(L^s\); use the \(H^{1/2}\) trace and a slightly lower fractional Sobolev order if needed. With \(w_t\in L^p\), Hölder's inequality and the fixed interior-mean-zero representatives in \(\mathcal H\) give compactness and operator-norm continuity of (8). The total weight is positive and continuous. The nonzero eigenvalues of the form operator are the reciprocals of the positive sloshing eigenvalues on \(W_t\), by conformal invariance of the Dirichlet energy and subtraction of the \(w_t\)-mean. For this identification the conformal energy spaces on either side agree modulo constants. Indeed a function locally in \(H^1\) with finite Dirichlet integral on a bounded Lipschitz domain is in \(H^1\) after fixing its mean on one compact interior subset. Apply Poincaré to its bounded truncations with that choice of mean and pass by Fatou. This applies to the two directions of conformal pullback. The traces correspond on the open surface because there the map extends smoothly across the line. They are simple by Part I on each \(W_t\). The ordered eigenvalues thus vary continuously, and for a fixed \(n\), the normalized eigenvector in \(\mathcal H\) may be chosen locally continuously in \(t\) by the spectral projection onto its isolated simple eigenvalue. Choose the representative with zero \(w_t\)-mean; this gives local strong continuity of the whole \(H^1\) function on the fixed half-disk.

#### Trace convergence at the contacts and on the interior

Strong \(H^1\) continuity alone is not enough to transport a zero count. Use the fixed conformal chart of the half-disk from Part I, Section 5, which has surface Jacobian comparable to \(r^{-1/2}\) near \(x=-r=0\), to \(r^{-3/2}\) as \(r\to\infty\), and distances to the corresponding endpoints comparable to \(r^{1/2}\) and \(r^{-1/2}\), respectively. In this chart the effective weights \(\omega_t=w_t\circ f_{\rm ref}\, f_{\rm ref}'\) therefore obey
\[
 \omega_t(-r)\le C r^{\gamma/2-1}\ (r\le1),\qquad
 \omega_t(-r)\le C r^{-1-\gamma/2}\ (r\ge1),
 \tag{9}
\]
uniformly in \(t\). The chart with the other contact finite obeys the same estimates. These are weights for the pulled-back Neumann data, not additional smoothness assumptions about the moving wall.

Fix any \(t_*\). Let \(A_t\) be the traces in this half-plane chart of the local continuous eigenvectors from (8) and let \(g_t=\lambda_n(t)\mathbf1_{x<0}\omega_t A_t\). Their \(\omega_t\)-weighted \(L^2\) norms are bounded because the eigenvectors are energy-normalized and the positive eigenvalue is locally bounded away from zero. Exactly as in Section 2, (9) yields a uniform \(L^1\cap L^q\) bound of \(g_t\) for some \(q>1\) and a uniform positive moment. The legitimate half-plane formula \(A_t'=-Hg_t\) applies (it uses the weak datum and these bounds, and does not require the weight in (2) to be monotone). It bounds \(A_t'\) uniformly in \(L^q\). The \(H^1\) convergence on the fixed half-disk supplies a bounded trace norm on a fixed interior subinterval to anchor constants. Hence \(A_t\) is uniformly bounded and Hölder on each compact real chart, including the finite contact. Using both charts, the traces on the **closed fixed interval** \(I_0\) are equicontinuous and bounded. Arzelà–Ascoli and the trace limit in \(L^2\) show convergence uniformly on that closed interval as \(t\to t_*\).

On interior compact intervals there is additionally \(C^1\) convergence. In the half-plane chart, \(g_t\) converges in \(L^1\) by the uniform trace convergence, weight domination (9), and continuity of \(\lambda_n(t)\). On a slightly larger interior interval it also converges in a fixed positive Hölder exponent smaller than the uniform one: there the weights \(\omega_t\) converge smoothly and the traces have the uniform Hölder bound, so use interpolation with uniform convergence. For \(Hg_t\) split by a fixed compactly supported cutoff equal to one in a neighborhood of the target interval. The far part converges uniformly there by the \(L^1\) bound and separation from the target. For the near part, the singular integral is controlled in supremum by the positive Hölder seminorm plus the integrable tail, subtracting the value of the integrand at the center in a symmetric neighborhood. Thus \(A_t'\to A_{t_*}'\) uniformly on the target interior interval. Composing with the fixed smooth chart on the open segment proves the desired local \(C^1\) convergence on \(I_0\).

The trace at \(t_*\) is nonzero at the endpoints by Section 2 and has only simple interior zeros by Section 3; analyticity and separation from the endpoints give only finitely many. Uniform convergence precludes new zeros near the endpoints or elsewhere outside small neighborhoods of these zeros, and \(C^1\) convergence gives exactly one zero in each neighborhood, with the same crossing behavior. Therefore the zero count for the \(n\)-th mode is locally constant along all of (7), including both endpoints. The same deformation connects a rectangle's sloshing problem to a half-disk. The two half-disks at \(t=0\) differ only by scaling, which does not affect zero count. For a rectangle of width \(L\) and depth \(h>0\), separation yields all the positive frequencies \((n\pi/L)\tanh(n\pi h/L)\) in this order and the free trace proportional to \(\cos(n\pi(x-a)/L)\). It has \(n\) simple zeros. Hence the original \(W\) has the same count, proving the theorem.

### 5. Comparison

[KKM, Corollary 2.9] proves the \(2n\) upper bound in the same normalization. Their §4(a) asks about \(n\) and separately whether two nodal arcs can emanate from one point on \(F\) or a contact. The exact boundary count here does not restore the false bottom-to-surface nodal-line assertion used in Kuttler's early proof; in particular the free-to-free nodal arcs exhibited by [KKM] are not excluded. The \(n=1\) boundary count is already in [K, Theorem 1.1]. The high-index sloshing asymptotics of Levitin–Parnovski–Polterovich–Sher and the generic simplicity theorem of Ghimenti–Micheletti–Pistoia do not give this all-index, all-domain boundary count. Fontelos–Lecaros–López-Ríos–Pérez previously use the conformal Hilbert representation for unique continuation and controllability; this paper uses the contact obstruction, a streamline crosscut and a fixed-reference topological deformation to address a different question. No assertion is made about a multiply connected tank, disconnected or curved free surface, a slit with two wet faces, or three dimensions.

* [KKM] V. Kozlov, N. Kuznetsov, O. Motygin, *On the two-dimensional sloshing problem*, Proc. Roy. Soc. A **460** (2004), 2587–2603, especially (1.1)–(1.5), §2 and §4(a), [DOI](https://doi.org/10.1098/rspa.2004.1303). Parallel 2003 discussion in [C. R. Mécanique, §4](https://comptes-rendus.academie-sciences.fr/mecanique/item/10.1016/S1631-0721%2803%2900105-0.pdf#page=6).
* [K] N. Kuznetsov, *The fundamental eigenfrequency is simple in the two-dimensional sloshing problem*, [arXiv:2305.12949](https://arxiv.org/pdf/2305.12949).
* J. R. Kuttler, *A nodal line theorem for the sloshing problem*, SIAM J. Math. Anal. **15** (1984), 1234–1237, [DOI](https://doi.org/10.1137/0515100).
* M. Levitin, L. Parnovski, I. Polterovich, D. A. Sher, *Sloshing, Steklov and corners: Asymptotics of sloshing eigenvalues*, [arXiv:1709.01891](https://arxiv.org/abs/1709.01891).
* M. Ghimenti, A. M. Micheletti, A. Pistoia, *On the simplicity of the sloshing eigenvalues*, [arXiv:2603.09857](https://arxiv.org/abs/2603.09857).
* M. Fontelos, R. Lecaros, J. López-Ríos, A. A. Pérez, *On the unique continuation property for the two-dimensional sloshing problem*, Z. Angew. Math. Phys. (2025), [DOI](https://doi.org/10.1007/s00033-025-02496-9).

