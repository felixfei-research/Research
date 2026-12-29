See the [revised paper](proof.pdf) for the current proof.

# Exact p-Wasserstein asymptotics in the multivariate central limit theorem at every lattice rank

**Felix Dongting Fei**  
December 17, 2026; clarification December 24, 2026

**Abstract.** For a fixed centred isotropic law in dimension \(d\) with finite moment of order \(p+2\), \(1<p<\infty\), we give the exact limit of \(\sqrt n\,W_p\) to the standard Gaussian. A torus transport problem accounts for the full, partial, and nonlattice cases. In quadratic transport the squared arithmetic and cumulant contributions add. In the rank-zero case and for \(p\ge2\), the Hermite field gives the exact coefficient precisely when \(p=2\) or the third cumulant tensor is a scalar multiple of a single tensor cube. A smooth two-dimensional product law supplies an explicit strict gap for every \(p>2\), with exact rational bounds at \(p=4\).

Part I gives the all-ranks coefficient. Part II proves the rank-zero characterization of equality with the Hermite field. Part III gives a direct product-law argument and an exact arithmetic witness. Equation and section numbers are local to each part.

## Part I: The sharp multivariate Wasserstein central limit coefficient at every lattice rank

The first Wasserstein coefficient of an iid central limit theorem can see arithmetic invisible to the cumulants. For vectors, we give its exact value at every finite transport order \(p>1\) and every lattice rank, including a law with some lattice directions and some nonlattice directions, under the moment assumption \(\mathbb E|X|^{p+2}<\infty\). In one dimension the theorem recovers the known Rio and Jirak formulas, with no novelty claimed in that dimension. The answer combines the third cumulant with a local transport problem on the lattice torus. In quadratic transport the squared coefficients add exactly; in general the two effects are coupled. This completes the multidimensional lattice-constant direction singled out after Corollary 1 in Bonis [B], rather than only giving a bound on its order.

### 1. The coefficient

Work in fixed dimension \(d\) with Euclidean cost. Let \(X,X_1,\ldots\) be identically distributed independent random vectors, \(\mathbb E X=0\), \(\mathbb E XX^T=I\), and \(\mathbb E|X|^{p+2}<\infty\), \(1<p<\infty\). Let \(\gamma\) have standard Gaussian density \(\rho\), let \(\mu_n\) be the law of \(n^{-1/2}\sum_{i=1}^n X_i\), and set
\[
 K=\mathbb E X^{\otimes3},\qquad
 P(x)=\tfrac16\sum_{ijk}K_{ijk}(x_ix_jx_k-3x_i\delta_{jk}).
\]
The resonance group, its span, and the primal lattice are
\[
 \Gamma=\{u:|\mathbb E e^{iu\cdot X}|=1\},\quad E=\operatorname{span}\Gamma,\quad H=E^\perp,\quad
 \Lambda=\{z\in E:\langle u,z\rangle\in2\pi\mathbb Z\text{ for every }u\in\Gamma\}.
\]
Write \(k=\dim E\). Let \(\mathcal V\) be the central Euclidean Voronoi cell of \(\Lambda\) in \(E\), \(c_\Lambda=\operatorname{vol}_k(\mathcal V)\), and \(m\) the probability Haar measure on \(E/\Lambda\). The zero-dimensional conventions are \(E=\Lambda=\mathcal V=\{0\}\), \(c_\Lambda=1\), and \(m\) a point mass. Write \(\pi_E\) for orthogonal projection and \([v]\) for the class of \(v\in E\). For each \(v\in\mathbb R^d\), define the cell cost
\[
 \Psi_p(v)=\inf_\nu \left\{\int |w|^p\,d\nu(w):
       [\pi_E w]_\#\nu=m,\quad \int w\,d\nu(w)=v\right\}.                 \tag{1}
\]
Here \(\nu\) ranges over probability measures with finite \(p\)th moment, and the first constraint means pushforward by \(w\mapsto[\pi_E w]\). No independence of the magnitude, perpendicular component and phase of \(w\) is imposed.

**Theorem.** With the distributional constraint as written,
\[
 \lim_{n\to\infty}\sqrt n\,W_p(\mu_n,\gamma)
 =\left[\min_{\substack{U\in L^p(\gamma;\mathbb R^d)\\-\operatorname{div}(\rho U)=\rho P}}
                      \int \Psi_p(U(x))\,d\gamma(x)\right]^{1/p}.       \tag{2}
\]
In particular,
\[
 \lim_{n\to\infty} nW_2(\mu_n,\gamma)^2
 =\frac{|K|_{\rm HS}^2}{18}
     +\frac{1}{c_\Lambda}\int_{\mathcal V}|z|^2\,dz.                    \tag{3}
\]
If \(K=0\), the coefficient in (2) is \((c_\Lambda^{-1}\int_{\mathcal V}|z|^p\,dz)^{1/p}\). If \(k=0\), the cell cost in (1) is \(|v|^p\), and (2) is the ordinary minimum Gaussian divergence cost of the nonlattice case. The location of the lattice translate never enters (1)–(3).

To check the setup, \(|\mathbb E e^{iu\cdot X}|^2=1-|u|^2+o(|u|^2)\) follows by expanding the characteristic function of \(X-X'\) with \(X'\) independent, using its finite second moment. Thus 0 is isolated in \(\Gamma\). Unit modulus holds exactly when \(e^{iu\cdot X}\) is constant a.s., which also shows \(\Gamma\) is a closed additive subgroup. A discrete subgroup of Euclidean space is a full lattice in its span. Its reciprocal lattice is \(\Lambda\). For \(x_*\) in the support of \(X\), continuity gives \(\pi_E X\in a+\Lambda\) a.s., \(a=\pi_E x_*\) (it suffices to use a basis of \(\Gamma\)). In particular, for \(t=n^{-1/2}\), \(\mu_n\) lies on the translated cylinders \(t(na+\Lambda)+H\).

A uniform \(Z\) on \(\mathcal V\) has zero mean (boundary ties are null); \(v+Z\) is feasible in (1). Hence \(|v|^p\le\Psi_p(v)\) by Jensen, with a finite upper bound \((|v|+R_\Lambda)^p\), \(R_\Lambda=\sup_{\mathcal V}|z|\). Translating a competing law by \(v'-v\) preserves its Haar phase, so \(\Psi_p^{1/p}\) is 1-Lipschitz by Minkowski. Mixing laws shows \(\Psi_p\) is convex. The divergence constraint is nonempty: \(V=\nabla P/3\) solves it by the Gaussian Hermite identity \((-\Delta+x\cdot\nabla)P=3P\). The minimum in (2) is attained by coercivity, weak lower semicontinuity of the convex integral, reflexivity, and closure of the distributional constraint (test gradients belong to \(L^{p/(p-1)}(\gamma)\)).

### 2. A two-scale lower bound

For any \(f\in C_c^\infty(\mathbb R^d)\) we have the weak first Edgeworth expansion
\[
 t^{-1}\left(\int f\,d\mu_n-\int f\,d\gamma\right)\longrightarrow\int fP\,d\gamma.       \tag{4}
\]
Indeed replace the \(n\) summands one at a time by independent standard Gaussians, and expand \(f\) through order three about the sum missing the replaced term. Order 1 and 2 cancel. The remainder per term is \(o(t^3)\) uniformly: it is bounded by \(C t^3\mathbb E[|X|^3\omega(t|X|)]\) and the Gaussian counterpart for a bounded modulus of continuity \(\omega\) tending to zero. The hybrid missing-term laws tend weakly to \(\gamma\) uniformly in the replacement index, since their characteristic functions are products of powers of \(\mathbb E e^{it u\cdot X}\) and \(e^{-t^2|u|^2/2}\), totaling \(n-1\) factors, and both functions are \(1-t^2|u|^2/2+o(t^2)\) for each fixed \(u\). Thus the averaged third-derivative term tends to \(\sum K_{ijk}\mathbb E\partial_{ijk}f(G)/6=\int f P\,d\gamma\), where \(G\sim\gamma\).

Consider a subsequence along which \(t^{-p}W_p^p\) tends to its liminf, finite without loss. Couple \(G\sim\gamma\) and \(Y_n\sim\mu_n\) optimally; put \(w_n=(Y_n-G)/t\) and \(s_n=[\pi_E G/t-na]\). The joint law of \((G,s_n)\) converges to \(\gamma\otimes m\): each nonzero torus Fourier mode integrates against an oscillation \(e^{i\langle u,G\rangle/t}\), \(u\in\Gamma\setminus\{0\}\), times a unit translate phase, so the Riemann–Lebesgue lemma gives the convergence first for product tests, then for all bounded continuous tests by approximation and tightness. A subsequence of \((G,s_n,w_n)\) therefore has a weak limit with first two marginals \(\gamma\otimes m\). Its support satisfies \(s+[\pi_E w]=0\) by continuity of the torus group operations. Consequently the conditional law of \(w\) given \(G=x\) has Haar phase for almost every \(x\).

The \(p>1\) moment bound gives uniform integrability of \(w_n\) in first moment. Thus \(U(x)=\mathbb E[w\mid G=x]\) satisfies \(\int\nabla f\cdot U\,d\gamma=\int fP\,d\gamma\): subtract \(\nabla f(G)\cdot w_n\) from \((f(Y_n)-f(G))/t\); its absolute expectation is bounded by \(\mathbb E[|w_n|\widetilde\omega(t|w_n|)]\to0\), with bounded \(\widetilde\omega\) the gradient modulus. Use (4) and convergence of bounded-truncation tests in \((G,w_n)\). Fatou in the weak limit gives \(\mathbb E|w|^p\le\liminf \mathbb E|w_n|^p\), so \(U\in L^p(\gamma)\). Conditional use of (1) proves the lower bound in (2).

### 3. Mixed lattice Fourier approximation at the stated moment

For \(\varepsilon>0\) fixed, let \(Z_H\) be independent and symmetric on \(H\), with Schwartz density and smooth compactly supported characteristic function \(b\) (take the normalized squared modulus of the inverse Fourier transform of a real even smooth bump). Take \(Z_H=0\) if \(H=\{0\}\). Replace \(X\) by \(Y=X\) on \(\{|X|\le t^{-1}\}\) and \(Y=x_*\) otherwise, and let \(\widetilde\mu_{t,\varepsilon}\) be the law of \(t\sum Y_i+\varepsilon t Z_H\) for iid copies. Truncation preserves the translate of the lattice projection. It costs \(o(t)\) in \(W_p\): if \(N\) counts discarded summands, the \(p\)th power of their total error is bounded by \(N^{p-1}\sum_i |t(X_i-x_*)|^p1_{\{|X_i|>1/t\}}\). Conditional on the indicated tail in one summand, the remaining count has uniformly bounded exponential moments, since \(n\Pr(|X|>1/t)=o(t^p)\). The expectation of the bound is \(O(n t^p)\mathbb E[|X-x_*|^p1_{\{|X|>1/t\}}]=o(t^p)\). It follows that
\[
 W_p(\widetilde\mu_{t,\varepsilon},\mu_n)\le \varepsilon t\|Z_H\|_p+o(t).             \tag{5}
\]

Use the reference measure
\[
 \mathfrak m_t=c_\Lambda t^k\sum_{z\in t(na+\Lambda)}\delta_z\otimes dx_H .
\]
The density \(g_{t,\varepsilon}=d\widetilde\mu_{t,\varepsilon}/d\mathfrak m_t\) exists (by complement smoothing or by counting alone when \(k=d\)). Put \(r=p+2\), \(M=\lfloor r\rfloor\), \(J=M-2=\lfloor p\rfloor\). There are real polynomials \(P_1=P,P_2,\ldots,P_J\), independent of \(t\) for fixed \(\varepsilon\), all of mean zero under \(\gamma\), such that
\[
 \int(1+|y|^p)
        \left|g_{t,\varepsilon}(y)-\rho(y)\Big(1+\sum_{j=1}^Jt^jP_j(y)\Big)\right|
           \,d\mathfrak m_t(y)=o(t^p).                                  \tag{6}
\]
We give the mixed-group and moment details.

Use the Fourier sign \(+i\), \(A_t(u)=\mathbb E e^{it u\cdot Y}\). Let \(F\) be the centered reciprocal parallelepiped of \(\Gamma\) in \(E\); its closure contains no nonzero element of \(\Gamma\). The inverse transform for \(g_{t,\varepsilon}\) integrates \(A_t^n b(\varepsilon t u_H)e^{-iu\cdot y}\) over \((F/t)\times H\) with factor \((2\pi)^{-d}\) by Fourier series on the lattice and Fourier inversion on \(H\). Indeed the volume of \(F/t\) is \((2\pi)^k/(c_\Lambda t^k)\), exactly compensating the reference weight. The characteristic function and its derivatives under a shift \(u\mapsto u+v/t\) for \(v\in\Gamma\) have multiplier \(e^{i n v\cdot a}\) (for \(A_t^n\)). This multiplier cancels the inverse Fourier factor at every \(y\) in the support cylinders. A cutoff \(\chi(tu_E)\) supported in \(F^\circ\) and equal to 1 near 0 will be applied to the Gaussian-polynomial approximation in frequency; it makes the approximation and all its derivatives zero at the reciprocal boundaries. When \(k=0\) omit \(F\) and \(\chi\); when \(H=\{0\}\) use \(b=1\).

Choose a fixed derivative order \(D>d+p+M+2\). On \(|u|\le t^{-1/10}\), \(A_t\) stays near 1. For \(1\le j\le M\), the moment tensors of \(tY\) differ from those of \(tX\) by \(o(t^r)\) because \(\mathbb E[|tX|^r1_{\{|tX|>1\}}]=o(t^r)\) and the substitute \(x_*\) is fixed. For \(M<j\le D\), \(\mathbb E |tY|^j=o(t^r)\): on \(|tX|\le1\) this is dominated convergence after division by \(t^r\), and the discarded part is again negligible. Derivatives of \(A_t\) through order \(M\) are \(O(t^j)\) at order \(j\), uniformly. Thus each derivative of \(\log A_t\) of order \(M+1\) through \(D\) is \(o(t^r)\) on the small ball: in each product of derivatives of \(A_t\), either a derivative of order \(>M\) occurs or the combined order yields \(O(t^{M+1})\). The branch of the log near 1 is used. At zero, the log derivatives up to \(M\) are the cumulants of \(tX\), times powers of \(i\), up to \(o(t^r)\) by the moment-cumulant identities. Applying Taylor also to each derivative gives
\[
 n\log A_t(u)=-|u|^2/2+\sum_{j=1}^{J} t^j C_j(u)+R_t(u),\qquad
 |\partial^\alpha R_t(u)|\le o(t^p)(1+|u|)^{M+1}\quad (|\alpha|\le D),       \tag{7}
\]
where \(C_j(u)=i^{j+2}\operatorname{cum}_{j+2}(u\cdot X)/(j+2)!\). For order above \(M\) use the uniform high-derivative bound directly. Here \(t^j C_j\) and \(R_t\) are uniformly small on this ball.

Expand \(b(\varepsilon t u_H)\exp(\sum_j t^jC_j(u))\) to degree \(J\) in \(t\). Taylor's integral bound and the chain rule give remainder \(O(t^{J+1})(1+|u|)^L\) for each indicated \(u\) derivative, with fixed \(L\): for any intermediate parameter in \([0,t]\), the polynomial exponent is uniformly bounded on the small ball. Restoring \(e^{R_t}\) adds \(o(t^p)\) times a fixed polynomial bound, including derivatives by (7). With the Gaussian factor these errors are \(o(t^p)\) in frequency \(L^1\), since \(J+1>p\). The retained terms are Gaussian times polynomials. At frequency zero all positive-order terms vanish. Symmetry of \(Z_H\) removes its linear Taylor term, so the first retained coefficient after inversion is \(\rho P\) by the Hermite identity.

On \(t^{-1/10}<|u|\le c/t\), the difference-variable characteristic function of \(Y-Y'\) and the uniformly bounded third moments of \(Y\) give \(|A_t(u)|\le e^{-c't^2|u|^2}\) with \(c,c'>0\) fixed, using \(\operatorname{Cov}(Y)\to I\). On the remaining region where \(b(\varepsilon t u_H)\) is supported, \(t u\) lies in a fixed compact set disjoint from \(\Gamma\) when \(|t u|\ge c\). The characteristic function of \(X\) has a gap there, and that of \(Y\) differs by at most \(2\Pr(|X|>1/t)\); hence \(|A_t|\) is bounded uniformly away from 1. Every derivative through order \(D\) of \(A_t^n b(\varepsilon t u_H)\) is at most \(C_\varepsilon(1+n)^D|A_t|^{n-D}\), since \(|tY|\le1\) for small \(t\). These middle and far integrals are smaller than every power of \(t\), as are the Gaussian-polynomial tails and derivatives of the cutoff. This proves the \(o(t^p)\) derivative bounds in frequency \(L^1\) for the difference with the cutoff approximation.

Integrate by parts \(D\) times along each generator direction of the reciprocal parallelepiped and each coordinate of \(H\). On opposite faces the inverse Fourier factor cancels the quasi-periodic multiplier just computed, for all derivative orders; the Gaussian approximation with cutoff vanishes there. The omitted Gaussian cutoff tail also has \(o(t^p)\) frequency derivatives over the full Euclidean frequency space. The resulting inverse error at the support cylinders is bounded by \(o(t^p)(1+|y|)^{-D}\) (the selected directions span \(\mathbb R^d\)). Finally \(\int(1+|y|)^{p-D}\,d\mathfrak m_t(y)\) is bounded uniformly in the phases and small \(t\): surround each lattice point by its translated \(t\mathcal V\) and compare the weight at the point and within the bounded-distance cell, then integrate in \(H\). This proves (6).

### 4. Matching exact atom weights by a smooth cell kernel

The upper bound uses the following class of kernels: a smooth nonnegative Lebesgue density \(\kappa(x,w)\) in \(w\) for each \(x\), with support in a fixed \(w\) ball, bounded derivatives of all orders and a fixed profile for \(x\) outside a compact set, such that its \(w_E\) phase is Haar. Let
\[
 U_\kappa(x)=\int w\kappa(x,w)\,dw,\qquad A_\kappa(x)=\int |w|^p\kappa(x,w)\,dw .
\]
For any \(U\in L^p(\gamma)\) and \(\eta>0\) we can choose such a kernel with
\[
 \|U_\kappa-U\|_{L^p(\gamma)}<\eta,\qquad
 (\textstyle\int A_\kappa\,d\gamma)^{1/p}
       \le(\textstyle\int\Psi_p(U)\,d\gamma)^{1/p}+\eta.                  \tag{8}
\]
For a fixed mean \(v\), take a nearly minimizing law in (1). Replace any tail outside a large ball by the bounded measurable representative in \(\mathcal V\) of its own phase, with perpendicular coordinate 0; this preserves phase and converges in \(p\)th mean to the original law. Convolve with a smooth compactly supported approximate identity in \(\mathbb R^d\); phase stays Haar because Haar convolved with any torus probability is Haar. This gives a compact smooth competing density whose mean and cost are arbitrarily close. Next approximate \(U\) in \(L^p(\gamma)\) by a bounded finite-valued function, using the 1-Lipschitz property of \(\Psi_p^{1/p}\) for its cost. Choose one such density per value. Mix them with smooth probability weights approximating the simple partition: use disjoint compact subsets inside its finitely many measurable sets, losing arbitrarily small \(\gamma\)-mass, then disjoint smooth cutoffs equal to 1 there and any fixed smooth cell density for the remaining weight. The finitely many means and costs stay bounded in this last approximation; the losses in both constraints in (8) can be made arbitrarily small. This proves (8) without a regularity assumption on optimal atom boundaries.

For each starting point \(x\), choose displacement \(w\) with \(w_E\in na-x_E/t+\Lambda\), giving the permitted \(w_E\) slices density \(c_\Lambda\kappa(x,w)\,dw_H\) under summation over those slices, and send \(x\) to \(x+tw\). The sum of these densities integrates to 1 for every \(x\), because Haar phase means the periodized \(w_E\) marginal equals \(1/c_\Lambda\) everywhere by smoothness. This defines a Markov kernel \(T_t\). If the source has Lebesgue density \(g\), the target density with respect to \(\mathfrak m_t\) is exactly
\[
 (T_tg)(y)=\int g(y-tw)\,\kappa(y-tw,w)\,dw
                     \quad (y\in t(na+\Lambda)+H).                    \tag{9}
\]
Indeed the prescribed target lattice coordinate determines \(w_E=(y_E-x_E)/t\) uniquely; in \(H\) the density change contributes \(t^{-\dim H}\) and the substitution \(x=y-tw\) contributes \(t^d\). The remaining factor \(c_\Lambda t^k\) is the reference weight. This identity controls the actual masses; it is not just a weak continuum approximation.

Let \(M_j(x)=\int w^{\otimes j}\kappa(x,w)\,dw\) and
\[
 L_j g=\frac{(-1)^j}{j!}\sum_{i_1,\ldots,i_j}
       \partial_{i_1}\cdots\partial_{i_j}\big(g(M_j)_{i_1\ldots i_j}\big),
 \qquad L_0g=g .
\]
In particular \(L_1g=-\operatorname{div}(g U_\kappa)\). Define real smooth functions \(A_0=\rho\) and recursively
\[
             A_j=\rho P_j-\sum_{i=1}^j L_i A_{j-i}\quad (1\le j\le J).
\]
Then \(A_j/\rho\) and its derivatives have polynomial growth, and \(\int A_j=0\) for \(j>0\); every \(L_i\) term for \(i\ge1\) is an integrable derivative with zero integral. Taylor's theorem in (9) on the fixed \(w\) support gives
\[
 T_t\left(\sum_{j=0}^J t^j A_j\right)
    = \rho\left(1+\sum_{j=1}^Jt^j P_j\right)+O(t^{J+1})(1+|y|)^B e^{-|y|^2/4}
\]
for a fixed \(B\), uniformly on the cylinders. The remainder is \(o(t^p)\) in \((1+|y|^p)d\mathfrak m_t\), by the same cell-to-integral comparison as in §3.

For positivity replace \(\sum_{j=0}^J t^j A_j\) by \(g_t^*=(1+h_t)\rho\): put a smooth cutoff on \(\sum_{j=1}^J t^j A_j/\rho\) equal to 1 on \(|x|\le|\log t|\), zero for \(|x|\ge 2|\log t|\), and subtract the Gaussian mean of the cutoff expression. This gives \(\|h_t\|_\infty=o(1)\), a probability for small \(t\), and a change smaller than every power of \(t\) in \((1+|x|^p)dx\) absolute error. Such change is also negligible after \(T_t\), because the kernel is Markov and all its displacements have size \(O(t)\). By (6) the target \(T_tg_t^*\) and \(g_{t,\varepsilon}\) now differ by \(o(t^p)\) in weighted \(L^1(d\mathfrak m_t)\). Couple common mass identically and the two remaining measures by their normalized product; the cost is bounded by \(2^{p-1}\) times the weighted absolute difference. Thus their Wasserstein distance is \(o(t)\).

To compare \(g_t^*dx\) with \(\gamma\), fix any admissible \(U\) in (2). In \(L^p(\gamma)\) one has
\[
 h_t/t\longrightarrow A_1/\rho=P+\rho^{-1}\operatorname{div}(\rho U_\kappa)
                     =-\rho^{-1}\operatorname{div}(\rho(U-U_\kappa)).
\]
For any mean-zero \(r\in L^p(\gamma)\) there is \(B\in L^p(\gamma;\mathbb R^d)\) with \(-\operatorname{div}(\rho B)=\rho r\) and \(\|B\|_p\le C_p\|r\|_p\): apply the Gaussian \(L^q\) Poincaré inequality, \(q=p/(p-1)\), to the functional \(\nabla f\mapsto\int fr\,d\gamma\), then Hahn–Banach and \(L^q\) duality. For example, Poincaré follows by writing \(f(G)-f(G')\) along the Gaussian rotation between independent \(G,G'\), the rotated tangent velocity being an independent Gaussian at each point. Apply the divergence result to \(r=h_t-t A_1/\rho\); the resulting \(B_t\) has \(\|B_t\|_p=o(t)\). The density interpolation \((1+s h_t)\rho\), \(0\le s\le1\), then has velocity \([t(U-U_\kappa)+B_t]/(1+s h_t)\). The dynamic Wasserstein bound [D], or the continuity-equation action inequality, gives
\[
             \limsup_{t\to0}t^{-1}W_p(\gamma,g_t^*dx)
                         \le\|U-U_\kappa\|_p .
\]
Here every density is bounded below relative to \(\rho\), the action is finite, and the curve is \(W_p\) continuous by the common-mass estimate.

For the transport cost of \(T_t\) itself, its cost divided by \(t^p\) from \(g_t^*dx\) is the integral of the bounded continuous periodization of \(c_\Lambda |w|^p\kappa(x,w)\), evaluated at phase \([na-x_E/t]\). Replacing \(g_t^*\) by \(\rho\) changes this by \(o(1)\). The same periodic averaging as in §2 gives the limit \(\int A_\kappa\,d\gamma\). The factors cancel because the phase has Haar density \(1/c_\Lambda\) on a fundamental cell. Combining the three couplings and (5),
\[
 \limsup_{n\to\infty}\sqrt n W_p(\mu_n,\gamma)
 \le \|U-U_\kappa\|_p+(\textstyle\int A_\kappa\,d\gamma)^{1/p}+\varepsilon\|Z_H\|_p .
\]
First use (8) with arbitrarily small \(\eta\), then send \(\varepsilon\downarrow0\); this proves the upper bound in (2).

### 5. Checks and genuinely multidimensional coupling

For any law in (1) with \(p=2\), the identity \(\int|w|^2=|v|^2+\int|w-v|^2\) and the Haar phase of \(w-v\) give \(\int|w-v|^2\ge c_\Lambda^{-1}\int_{\mathcal V}|z|^2\,dz\): the shortest representative in each phase is in \(\mathcal V\), with \(H\) component zero. Equality is attained by \(w=v+Z\), \(Z\) uniform on \(\mathcal V\). Thus the quadratic cell cost splits exactly, and the gradient \(V=\nabla P/3\) minimizes the first term in (2) by orthogonality to distributionally divergence-free differences (approximate its polynomial potential by compact cutoffs). Gaussian quadratic moments give \(\|V\|_2^2=|K|_{\rm HS}^2/18\), proving (3). At \(K=0\), select \(U=0\); for any \(v\), the same phase-wise shortest-representative inequality now for \(\int|w|^p\) shows this is optimal.

In \(d=1\) with span \(h\), \(\Psi_p(v)=h^{-1}\int_{v-h/2}^{v+h/2}|w|^p\,dw\). To see this, take \(\ell=(|v+h/2|^p-|v-h/2|^p)/h\). For the convex function \(F(w)=|w|^p-\ell w\), increments \(F(w+h)-F(w)\) are increasing and vanish at \(v-h/2\). For each residue class the representative in \([v-h/2,v+h/2]\) minimizes \(F\) among all lattice translates. Integrate the pointwise comparison and add back the common linear term. The Gaussian divergence constraint on the line has the unique \(L^p(\gamma)\) solution \(U=K(x^2-1)/6\) (the difference of two solutions is a constant divided by \(\rho\), not integrable unless zero). This recovers Rio's scalar formula for \(1<p\le2\) and Jirak's scalar power-cost formula for \(p\ge2\), in both lattice and nonlattice cases; it is a consistency check, not a new scalar result. At \(k=0\) it agrees with the previously obtained nonlattice variational formula instead.

For \(p\ne2\), replacing (1) by the independent shifted Voronoi law need not be correct. For \(d=2,\ E=\mathbb R e_1,\ \Lambda=h\mathbb Z e_1,\ v=(0,b)\) with \(b>0\), let \(Z\) be uniform on \([-h/2,h/2]\), and set \(Q=(Z^2+b^2)^{p/2-1}\). The independent shifted-cell candidate is \(w=(Z,b)\). The family \(w_\delta=(Z,b-\delta(Q-\mathbb E Q))\) keeps both constraints of (1). Its cost derivative at zero is \(-p b\operatorname{Var}Q<0\). Thus the mean shift and the cell fluctuation are not generally independent, even at rank one.

For an explicit correlated partially lattice example in (3), take \(B=\sqrt2\) with probability \(1/3\) and \(B=-1/\sqrt2\) otherwise, and let \(X=(B,\sqrt{1+B/2}\,G')\) with independent scalar standard Gaussian \(G'\). Its covariance is \(I\), its maximal lattice is \(h\mathbb Z e_1\) with \(h=3/\sqrt2\), and its nonzero skew entries are \(K_{111}=1/\sqrt2\) and \(K_{122}=K_{212}=K_{221}=1/2\). Hence the exact squared coefficient is \(3/8+5/72=4/9\). Coupling the first coordinate by its scalar quantile coupling and scaling an independent second Gaussian by its exact conditional standard deviation instead costs \(29/72+1/16=67/144\) at this squared scale: conditionally on the first sum \(Y_1\) the second has variance \(1+tY_1/2\), with \(\mathbb E Y_1^2=1\) and uniformly integrable squares. The simple conditional coupling is strictly worse. This example is not an independent proof of the optimum; it tests that (3) is not just a product calculation.

### Related statements and boundaries

- [B] Thomas Bonis, [arXiv:2305.14248v4](https://arxiv.org/pdf/2305.14248v4), pp. 2–4, Eq. (3), Corollary 1 and the lattice discussion after it. The general bound there has a non-sharp additional small-scale term; Eq. (5) gives an upper coefficient for a summand law with an absolutely continuous component and discusses its asymptotic optimality; a separately formalized pointwise equality conjecture is not stated there. Part II proves the full rank-zero result for \(p\ge2\) and determined equality with the proposed Hermite field. This note fills the missing arithmetic part of the multivariate first coefficient and gives the vector result also for \(1<p<2\); no improvement of higher-order rates is asserted when the first coefficient vanishes. Bonis's [December 2026 martingale result](https://arxiv.org/abs/2612.18228) addresses quantitative bounds, not this fixed-law arithmetic coefficient.
- Emmanuel Rio, [Theorem 1.2, ECP 16 (2011)](https://doi.org/10.1214/ECP.v16-1609), supplies the exact scalar lattice formula for \(1<p\le2\), also recorded by [B, Eq. (3)]. Moritz Jirak, [arXiv:2612.02925v1, Theorem 2.13, pp. 11–12](https://arxiv.org/pdf/2612.02925v1#page=11), already gives the exact scalar coefficient for every transport order \(p\ge2\) under a finite \((p+2)\)th moment, for lattice and nonlattice laws without Cramér or smoothness assumptions, and includes logarithmically weighted costs. Together these scalar results cover our entire scalar range. Jirak's Remark 2.12 anticipates multivariate extension of the log-augmented transport bounds, not a multivariate formula for the exact arithmetic coefficient; we do not claim a multivariate log-augmented result here. Alex Zhai, [PTRF 170 (2018), Proposition 1.2](https://sites.stat.washington.edu/jaw/COURSES/520s/523/HO.523.20/Zhai2018.PTRF.pdf), gives a lower bound for lattice vectors, not the exact coefficient with skew and general lattice. Sergey Bobkov, [PTRF 170 (2018), Theorem 1.3](https://www-users.cse.umn.edu/~bobko001/papers/2017_PTRF_CLT.for.W.p_online.version.pdf), gives scalar transport expansions under the Cramér condition, and [Bobkov 2013](https://www-users.cse.umn.edu/~bobko001/papers/2013_SPL_CLT.for.W_2.pdf) is a quadratic rate via entropy rather than this exact lattice coefficient. [Bobkov–Chistyakov–Götze](https://www-users.cse.umn.edu/~bobko001/papers/2014_PTRF_BCG_Non-iid.entropic.Berry-Esseen.pdf) provide non-iid entropic bounds and discuss the transport consequence. [Fu–Li, arXiv:2608.16144v2](https://arxiv.org/abs/2608.16144v2) prove Rényi expansions for lattice scalars against an already quantized Gaussian, not Wasserstein transport to a continuous Gaussian.
- A. M. Davie, [*Polynomial perturbations of normal distributions*, Theorem 11](https://webhomes.maths.ed.ac.uk/~sandy/polg.pdf), and [Zhang, arXiv:1609.08037](https://arxiv.org/pdf/1609.08037) develop higher-order couplings under Cramér-type hypotheses. Davie's [April 2026 chapter](https://doi.org/10.1007/978-3-032-03914-9_8) has a public Cornish–Fisher abstract and subscription body; [Cattaneo–Masini–Underwood, arXiv:2611.41795, §4.3](https://arxiv.org/pdf/2611.41795#page=15) explicitly records its scope as scalar iid with all moments and Cramér's condition. Their own approximation bounds are also not a fixed-law coefficient. [Fang–Su–Wang–Wang, arXiv:2610.35354, Example 4.1](https://arxiv.org/pdf/2610.35354#page=21), includes a coordinatewise lattice lower bound for an infinite-dimensional slow-rate example; it does not identify the finite-dimensional first coefficient. The public manuscript, dedicated math-AI index and internal inventory checks through 2026-12-15 produced no matching multivariate theorem for arbitrary nonzero lattice rank and finite \(p+2\) moments. This is a scoped search, not an absolute priority claim.
- [D] Ambrosio, Gigli and Savaré, *Gradient Flows*, 2nd ed., Theorem 8.3.1, supplies the usual dynamic bound for the transport estimates. Fourier local limits, scalar quantization, and the Gaussian negative Sobolev estimate are tools, not novelty claims. The new multivariate step is the torus-constrained limit and the recovery kernel matching the genuine atom masses rather than freezing a Gaussian dequantization.


## Part II: The sharp Wasserstein CLT coefficient for nonlattice vectors

All costs are Euclidean, dimension $d$ fixed. Write $\gamma$ for standard Gaussian measure with density $\rho$. Let $2\le p<\infty$, $q=p/(p-1)$. Let $X$ have mean zero, covariance $I$, finite $(p+2)$-moment and

$$
|\mathbb E e^{iu\cdot X}|<1\quad(0\ne u\in\mathbb R^d).
\tag{NL}
$$

Equivalently no nonzero linear functional of $X$ is supported on a translate of a one-dimensional lattice (by equality in the triangle inequality). A nonzero absolutely continuous component suffices. No uniform Cramer gap at infinity is imposed. This includes discrete laws, e.g. the standardized uniform law on $0,1,\sqrt2$ and its independent products. It excludes partial lattices, even those not on a full-rank discrete lattice.

Put $K=\mathbb E X^{\otimes3}$,
$P(x)=\sum_{ijk}K_{ijk}(x_ix_jx_k-3x_i\delta_{jk})/6$
and $V=\nabla P/3$. Then $V_i=\sum_{jk}K_{ijk}(x_jx_k-\delta_{jk})/6$ and $-\operatorname{div}(\rho V)=P\rho$.

**Theorem.** For the normalized iid sum law $\mu_n$,

$$
\lim_{n\to\infty}\sqrt n\,W_p(\mu_n,\gamma)
=\sup_{\varphi\in C_c^\infty,\ \|\nabla\varphi\|_{L^q(\gamma)}\le1}
\int\varphi P\,d\gamma
=\min_{-\operatorname{div}(\rho U)=P\rho}\|U\|_{L^p(\gamma)}.
\tag{1}
$$

The constraint is distributional. This constant is positive for $K\ne0$. It equals the Hermite upper coefficient $\|V\|_p$ if and only if $p=2$ or $K=\lambda e^{\otimes3}$ for some unit vector $e$ and real $\lambda$ (including zero). Thus the pointwise reading of the discussion after Corollary 1 (5) of [Bonis, v4](https://arxiv.org/pdf/2305.14248v4#page=3) is distinguished from uniform or exponent sharpness. The $K=0$ conclusion is only little-oh at this scale.

### 1. A weighted approximation at critical moments

Let $t=n^{-1/2}$, $r=p+2$, $m=\lfloor r\rfloor$, $l=m-2$. Truncate $Y=X1_{\{|X|\le1/t\}}$ without recentering. The normalized sum changes by $o(t)$ in $L^p$. Indeed if $N$ counts discarded observations then the $p$th power of the discarded norm is bounded by $N^{p-1}\sum_i |tX_i|^p1_{\{|tX_i|>1\}}$. Its expectation is bounded by
$n\mathbb E[|tX|^p1_{\{|tX|>1\}}]\mathbb E(1+N_{-1})^{p-1}=o(t^p)$,
where $N_{-1}$ omits the first trial and has uniformly bounded exponential moment since $n\Pr(|tX|>1)=o(t^p)$.

Choose an independent symmetric random vector $Z$ with Schwartz density and smooth compactly supported characteristic function $k$: normalize the squared modulus of the inverse Fourier transform of a nonzero real even smooth bump. For **fixed** $\varepsilon>0$ add $\varepsilon t Z$ to the normalized truncated sum. Write $g_t$ for its density. We claim that for fixed real polynomials $P_j$ (possibly depending on $\varepsilon$), $P_1=P$, all of Gaussian mean zero,

$$
\int(1+|x|^p)\left|g_t(x)-\rho(x)(1+\sum_{j=1}^{l}t^jP_j(x))\right|dx=o(t^p).
\tag{2}
$$

Here are details to justify the fractional endpoint and the derivative bounds needed for this weight. Use the Fourier sign $+i$, set $a_t(u)=\mathbb E e^{itu\cdot Y}$, and take a fixed integer $D>p+d+m+2$. On $|u|\le t^{-1/10}$, $a_t$ is uniformly close to 1. For every order $j\le m$ the moment tensor of $tY$ differs from $t^j\mathbb E X^{\otimes j}$ by $o(t^r)$ for $j\ge1$, by the integrable $r$th moment tail. For $m<j\le D$, $\mathbb E|tY|^j=o(t^r)$ by dominated convergence after division by $t^r$. Thus every derivative of $\log a_t$ of order $m+1$ through $D$ is uniformly $o(t^r)$ there: in the chain rule a product either includes a higher derivative of $a_t$, or has size $O(t^{m+1})$ or smaller. At zero, derivatives up to order $m$ agree with the corresponding cumulants of $tX$ times powers of $i$, up to $o(t^r)$, by the moment-cumulant polynomial. Taylor's theorem applied also to derivatives now gives

$$
n\log a_t(u)=-|u|^2/2+\sum_{j=1}^{l}t^j C_j(u)+R_t(u),\qquad
|\partial^\alpha R_t(u)|\le o(t^p)(1+|u|)^{m+1},\quad |\alpha|\le D,
$$

where $C_j(u)=i^{j+2}\kappa_{j+2}(u\cdot X)/(j+2)!$, with $\kappa$ the scalar cumulant. The little-oh is uniform on this ball. The polynomial sum and remainder are uniformly $o(1)$ there, since $p-(m+1)/10>0$. Expand
$k(\varepsilon t u)\exp(\sum_j t^j C_j(u))$
in $t$ through degree $l$. For all the indicated $u$ derivatives the error is bounded by $O(t^{l+1})(1+|u|)^M$ for a fixed $M$: Taylor's integral remainder differentiates only polynomials, bounded derivatives of $k$, and an exponential uniformly bounded for parameters between zero and $t$. Reinstating $R_t$ adds $o(t^p)$ times a fixed polynomial growth bound by the chain rule. Multiplication by the Gaussian factor gives $o(t^p)$ in $L^1(du)$ for every derivative through $D$. The retained terms are Gaussian times polynomials, with constant coefficient in $t$ the standard Gaussian transform. Their inverse transforms give the polynomials in (2); the positive orders vanish at frequency zero, and symmetry of $Z$ leaves the first term $C_1$ unchanged, giving $P_1=P$ by Gaussian differentiation.

For $t^{-1/10}<|u|\le c/t$ one has $|a_t(u)|\le e^{-c' t^2|u|^2}$ with fixed positive $c,c'$ for all sufficiently small $t$. This follows by Taylor expanding the characteristic function of $Y-Y'$ with $Y'$ an independent copy, using uniform third moments and covariance tending to $2I$ for the difference. On $c/t\le|u|\le A_\varepsilon/t$, where $A_\varepsilon$ contains the scaled Fourier support, $|a_t|$ is uniformly below one for fixed $\varepsilon$, by (NL), compactness and the uniform characteristic function error $\le2\Pr(X\ne Y)$. Each derivative through order $D$ of $a_t^n k(\varepsilon t u)$ is bounded on these regions by $C_\varepsilon(1+n)^D |a_t|^{n-D}$ by the product rule and $|tY|\le1$. The resulting integrals are smaller than every power of $t$; outside the support only Gaussian polynomial tails remain. Fourier inversion therefore bounds the pointwise error times $1+\sum_i |x_i|^D$ uniformly by $o(t^p)$, proving (2).

### 2. From (2) to (1)

Cut off $\sum_j t^jP_j$ outside $|x|\le|\log t|$ and subtract its Gaussian mean, calling the result $h_t$. This changes the approximation by less than any power of $t$ in the weighted integral and in $L^p(\gamma)$ for the polynomial factor. We have $\|h_t\|_\infty=o(1)$ and $h_t/t\to P$ in $L^p(\gamma)$. Hence $(1+h_t)\gamma$ is a probability and its distance from $g_t\,dx$ is $o(t)$: couple common mass identically and residual masses independently, bounding cost by $2^{p-1}$ times the $|x|^p$-weighted absolute difference.

For centered $h\in L^p(\gamma)$ denote the supremum in (1) with $h$ in place of $P$ by $N(h)$. Gaussian $L^q$ Poincare gives $N(h)\le C_q\|h\|_p$ (also by integrating the derivative of $\varphi(G\cos s+G'\sin s)$ from $0$ to $\pi/2$ for independent Gaussians, using independence of the rotated position and velocity). Hahn-Banach on the space of test gradients and $L^q$ duality identify $N(h)$ with the stated minimum for $h$.

Choose a minimizing $U_t$ for $h_t$. The curve $(1+s h_t)\gamma$, $0\le s\le1$, has velocity $U_t/(1+s h_t)$ by the distributional constraint. It is $W_p$ continuous by the same common-mass estimate. The continuity equation bound [AGS, Thm. 8.3.1, also stated as Thm. 5.1 in G] yields distance between its endpoints at most
$(1-\|h_t\|_\infty)^{-1/q} N(h_t)=tN(P)+o(t)$.
Conversely, for a smooth compact test, Taylor expansion under an optimal coupling from $\gamma$ bounds $\int\varphi h_t\,d\gamma$ by $\|\nabla\varphi\|_q W_p + O_\varphi(W_p^2)$ for this endpoint distance, using $p\ge2$. Divide by $t$ and take the supremum after the lower limit. This proves the limit $N(P)$ for the approximant. The original law differs by at most $\varepsilon t\|Z\|_p+o_\varepsilon(t)$ in distance. First take $n\to\infty$, then $\varepsilon\downarrow0$. This proves (1), with positivity by testing a nonzero polynomial $P$.

### 3. Equality

For $p=2$ the gradient $V$ minimizes by orthogonality to all admissible differences (cut off its polynomial potential at infinity). For $p>2$, minimality forces $|V|^{p-2}V$ to have vanishing curl in every coordinate plane: vary by $\rho^{-1}(\partial_j\chi\,e_i-\partial_i\chi\,e_j)$ for arbitrary smooth compactly supported $\chi$. Since $V$ is a gradient, on $V\ne0$ this says $\nabla |V|^2$ is parallel to $V$. For nonzero $K$ the resulting polynomial minors vanish identically. Taking top homogeneous parts, with $H=K[x,x,x]/6$ and $A=|\nabla H|^2$, gives $\nabla A$ parallel to $\nabla H$. By Euler homogeneity, $3H\nabla A=4A\nabla H$. On a ball where $H\ne0$ this implies $A^3=cH^4$ with $c>0$, hence identically. Unique factorization over the reals and coprimality of $3,4$ force the cubic $H$ to be a constant times a linear cube. Conversely for this form $|V|^{p-2}V$ depends only on $e\cdot x$ and points along $e$. It is the gradient of a $C^1$ potential of polynomial growth with polynomially bounded gradient, hence a limit in $L^q(\gamma)$ of test gradients by cutoff and mollification. It annihilates every admissible difference, proving minimality by convexity. The zero case is immediate.

### Context

The negative Sobolev derivative and minimum-velocity ideas are established transport theory, not claimed here. [G] Goldfeld, Kato, Nietert and Rioux, [arXiv:2203.00159](https://arxiv.org/pdf/2203.00159), Lemma 3.2 and Proposition 3.3, give directional derivatives; [AGS] Ambrosio, Gigli and Savare, *Gradient Flows*, 2nd ed., Thm. 8.3.1, supplies the dynamic bound. Compare Davie, [Polynomial perturbations of normal distributions](https://webhomes.maths.ed.ac.uk/~sandy/polg.pdf), Thm. 11 and its multivariate quadratic-cost applications, and Zhang, [arXiv:1609.08037](https://arxiv.org/pdf/1609.08037), Thm. 1.7 and Cor. 1.10, for higher-order couplings under Cramer's condition. Here the point is the finite-moment passage under (NL) to the exact coefficient, and classification of when the specific Hermite field gives it.


## Part III: A strict gap in the Hermite coefficient for the multivariate Wasserstein CLT

### 1. Statement and interpretation

Use the Euclidean norm inside the cost $|x-y|^p$ throughout. Write $\gamma_d$ for standard Gaussian measure, $\|U\|_p=(\int |U|^p\,d\gamma_d)^{1/p}$ for vector fields, and $\mu_n$ for the law of the sum of $n$ independent copies of a centered isotropic vector $X$, divided by $\sqrt n$. Let

$$
B_p(X)=\|V\|_p,\qquad
V_i(z)=\frac16\sum_{j,k}\mathbb E[X_iX_jX_k](z_jz_k-\delta_{jk}).
$$

Bonis [B, Corollary 1, p. 3, (5), numbering of arXiv v4] proves $\limsup\sqrt n\,W_p(\mu_n,\gamma_d)\le B_p(X)$ for $2\le p<\infty$ under a finite $(p+2)$-moment and a nonzero absolutely continuous component. The discussion immediately after (5) conjectures asymptotic optimality when the third moment is nonzero, by analogy with the one-dimensional formula (4). It does not separately formalize a pointwise equality conjecture. We address equality for each fixed law. Neither the upper bound, the exponent $1/2$, nor the best universal multiplier over all laws is refuted.

**Theorem.** Take two independent copies of

$$
Y=(G+E-1)/\sqrt2,\qquad G\sim N(0,1),\quad E\sim{\rm Exp}(1)
$$

as the coordinates of $X$, with $G,E$ independent. Put $a=1/(6\sqrt2)$. Then for every fixed $2<p<\infty$,

$$
0<\liminf_{n\to\infty}\sqrt n\,W_p(\mu_n,\gamma_2)
\le\limsup_{n\to\infty}\sqrt n\,W_p(\mu_n,\gamma_2)<B_p(X).
$$

In particular, with $L_n=\sqrt n\,W_4(\mu_n,\gamma_2)$,

$$
120\le\liminf (L_n/a)^4\le\limsup (L_n/a)^4
\le \frac{8330117}{65536}<128=(B_4(X)/a)^4.
$$

The law is smooth, everywhere positive, and has all moments. Indeed $Y$ is a Gaussian convolution up to scaling and translation, and has mean zero, variance one and third moment $1/\sqrt2$. All mixed third moments vanish. Thus, writing $f(x)=x^2-1$ and $F(x,y)=(f(x),f(y))$, one has $V=aF$.

### 2. First displacement of the scalar quantile

Let $t=n^{-1/2}$, let $H_n$ be the CDF of the normalized sum of $n$ copies of $Y$, and let $\Phi,\phi$ denote standard normal CDF and density. We show that $T_n=H_n^{-1}\circ\Phi$ satisfies

$$
t^{-1}(T_n-{\rm id})\longrightarrow af\quad\text{in }L^p(\gamma_1)
\qquad(2\le p<\infty).
\tag{1}
$$

Here is a direct verification of the first Edgeworth term. With characteristic function convention $\mathbb E e^{iuY}$, that of the normalized sum is

$$
\psi_n(u)=e^{-u^2/4}\left(\frac{e^{-itu/\sqrt2}}{1-itu/\sqrt2}\right)^n .
$$

For $|u|\le t^{-1/8}$, the logarithm expanded at zero gives
$\log\psi_n(u)=-u^2/2+ta(iu)^3+O(t^2|u|^4)$, with logarithm taken by the displayed product. Hence on this range

$$
|\psi_n(u)-e^{-u^2/2}(1+ta(iu)^3)|
\le C t^2 e^{-u^2/2}(|u|^4+|u|^6).
$$

Outside it use $|\psi_n(u)|\le e^{-u^2/4}$. Therefore the difference divided by $u$ has $L^1(du)$ norm $O(t^2)$. Fourier inversion for the CDF difference (invert the difference divided by $-iu$, differentiate and use vanishing at infinity) yields uniformly in $x$

$$
H_n(x)=\Phi(x)-ta f(x)\phi(x)+O(t^2).
$$

Indeed the correction to the density is $ta(x^3-3x)\phi(x)$. For any fixed $x$ and $\varepsilon>0$, substitution of $x+t(af(x)\pm\varepsilon)$ brackets $\Phi(x)$ for all sufficiently large $n$. This gives pointwise convergence in (1).

To pass to the norm, choose any fixed $q>p$. The scalar monotone rearrangement is optimal for the convex cost $|x-y|^q$. By the **upper bound only** in [B, (5)] in dimension one at exponent $q$, the $L^q$ norms of $t^{-1}(T_n-{\rm id})$ remain bounded. All hypotheses hold, including the moment of order $q+2$. Uniform integrability gives (1). No assertion of scalar or multivariate sharpness from [B] is needed; in particular Rio's range in [R] is not extrapolated to $p=4$.

### 3. Improving the product coupling

Let $Q_n(x,y)=(T_n(x),T_n(y))$. Its pushforward of $\gamma_2$ is $\mu_n$. By (1) and the triangle inequality, $t^{-1}(Q_n-{\rm id})\to aF$ strongly in $L^p(\gamma_2)$. Write $\rho$ for the density of $\gamma_2$. For $h\in C_c^\infty(\mathbb R^2)$ put

$$
W_h=\rho^{-1}\big(\partial_y(\rho h),-\partial_x(\rho h)\big).
$$

Then $\operatorname{div}(\rho W_h)=0$. The global flow $S_s$ of $W_h$ preserves $\gamma_2$, since $\rho(S_s z)\det DS_s(z)$ is constant in $s$ by the Jacobian equation. For any fixed real $b$, $Q_n\circ S_{abt}$ is again an exact transport from $\gamma_2$ to $\mu_n$, and

$$
\frac{Q_n\circ S_{abt}-{\rm id}}{t}
=\left(\frac{Q_n-{\rm id}}t\right)\circ S_{abt}
 +\frac{S_{abt}-{\rm id}}{t}
\longrightarrow a(F+bW_h)\quad\text{in }L^p(\gamma_2).
$$

Indeed the norm of the composed error is unchanged, $F\circ S_{abt}\to F$ by compact support of the perturbation, and the last quotient converges uniformly to $abW_h$ by the flow equation. Consequently

$$
\limsup\sqrt n\,W_p(\mu_n,\gamma_2)\le a\|F+bW_h\|_p .
\tag{2}
$$

For $p>2$ let $C=|F|^{p-2}F$. On $\{F\ne0\}$,

$$
\partial_x C_2-\partial_y C_1
=2(p-2)|F|^{p-4}(x-y)f(x)f(y).
$$

This is nonzero at $(2,0)$. By integration by parts the derivative at $b=0$ of $\|F+bW_h\|_p^p$ is $p\int h(\partial_x C_2-\partial_y C_1)\,d\gamma_2$. A nonnegative nonzero bump sufficiently near $(2,0)$ makes it strictly negative. Fixing a sufficiently small $b>0$ proves the strict upper gap. On the other hand any coupling costs at least the sum of the two scalar optimal $p$-costs, since $(r^2+s^2)^{p/2}\ge |r|^p+|s|^p$. By (1) the lower limit of $(\sqrt n\,W_p/a)^p$ is at least $2\int |f|^p\,d\gamma_1>0$.

### 4. A rational gap certificate at order four

For the polynomial $h=(x-y)(xy+1)$, the same formula for $W_h$ gives

$$
W=\big(x(y^3-3y)-f(x)f(y),\ y(x^3-3x)-f(x)f(y)\big).
$$

Inequality (2) still holds with this $W$: first use $h_R=h\chi(\cdot/R)$ with a smooth compactly supported cutoff $\chi$ equal to one near zero. After taking the limsup for each fixed $R$, send $R\to\infty$. The fields converge in $L^4(\gamma_2)$ by polynomial domination, including the cutoff derivative terms. No global polynomial flow is assumed.

Put $A=|F|^2,\ D=F\cdot W,\ J=|W|^2$. The matrix of Gaussian inner products in the order $(A,D,J)$ is

$$
\begin{pmatrix}
128&-32&1344\\
-32&560&-6720\\
1344&-6720&115968
\end{pmatrix}.
$$

These finite sums are obtained by expanding each product and replacing $x^i y^j$ by $m_i m_j$, where $m_0=1,\ m_1=0,\ m_{k+2}=(k+1)m_k$. Thus

$$
\|F+bW\|_4^4
=\mathbb E(A+2bD+b^2J)^2
=128-128b+4928b^2-26880b^3+115968b^4.
$$

At $b=1/64$ this is $8330117/65536$. Since $\int f^4\,d\gamma_1=60$, the lower bound in Section 3 is $120$. This proves all assertions.

**Scope.** At $p=2$ the product quantile is exactly optimal by additivity of squared Euclidean cost. Replacing the second coordinate by an independent standard Gaussian makes the one-coordinate coupling exactly optimal for every $p\ge2$ by projection, and (1) gives the full Hermite coefficient. Thus a uniform multiplicative improvement of (5) over all laws is impossible. The obstruction above is to pointwise optimality of a particular velocity, not to the classical minimal-velocity principle of optimal transport.

### References

[B] T. Bonis, [Improved rates of convergence for the multivariate Central Limit Theorem in Wasserstein distance](https://arxiv.org/pdf/2305.14248v4#page=3), arXiv:2305.14248v4, 29 April 2024, Corollary 1 and following discussion. Journal record: [Electronic Journal of Probability 29 (2024), paper 78](https://doi.org/10.1214/24-EJP1134).

[R] E. Rio, [Asymptotic constants for minimal distance in the central limit theorem](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/view/1609/0.html), Electronic Communications in Probability 16 (2011), 96-103.

